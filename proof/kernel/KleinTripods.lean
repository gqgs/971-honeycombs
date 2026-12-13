import KleinTripodSupports

namespace FreeInventory.Klein
open Census Census.Geometry Set
noncomputable section

theorem radial_smul {o : Point} {C : Cell} (base : o∈C) {v : Triple} (h : v∈radial o C)
    {s : ℝ} (sp : 0≤s) : s • v∈radial o C := by
  by_cases z : s=0
  · exact ⟨1,by norm_num,by simpa [z] using mem_image_of_mem flat base⟩
  obtain ⟨t,tp,mem⟩ := h
  exact ⟨t/s,div_pos tp (lt_of_le_of_ne sp (Ne.symm z)),by simpa [smul_smul,div_mul_cancel₀ _ z] using mem⟩

theorem radial_add {o : Point} {C : Cell} (base : o∈C) (conv : Convex ℝ (flat '' C))
    {u v : Triple} (au : u∈radial o C) (av : v∈radial o C) : u+v∈radial o C := by
  obtain ⟨s,sp,sm⟩ := au
  obtain ⟨t,tp,tm⟩ := av
  let m := min s t
  have mp : 0<m := lt_min sp tp
  have both := conv (shorter conv base mp (min_le_left _ _) sm)
    (shorter conv base mp (min_le_right _ _) tm) (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  refine ⟨m/2,by linarith,?_⟩
  convert both using 1; module

/-- Normalization here is for ray identity; the hyperbolic metric is carried
by the actual fixed-distance endpoints. -/
structure Tripod (k : Kind) (C : Cell) (o : Point) where
  basis : Module.Basis (Fin 3) ℝ Triple
  tip : Fin 3→Point
  placement : ∃ (g : Motion) (a : Z3) (ha : a∈sites k), modelCopy C k g ∧
    o=g.toEquiv (placedSite k a ha) ∧ ∀ i, tip i=endpoint g ha i
  edge : ∀ i, corner k C (tip i) ∧ coshSq o (tip i)=64
  ray_eq : ∀ i, basis i=‖flat (tip i)-flat o‖⁻¹ • (flat (tip i)-flat o)
  unit : ∀ i, ‖basis i‖=1
  cone : ∀ v, v∈radial o C ↔ ∀ i, 0≤basis.repr v i

theorem actual_tripod {k : Kind} {C : Cell} {o : Point} (co : corner k C o) : Nonempty (Tripod k C o) := by
  classical
  obtain ⟨g,copy,p,⟨a,ha,peq⟩,rfl⟩ := co
  have pe : p=placedSite k a ha := Subtype.ext peq
  subst p
  subst C
  let O := g.toEquiv (placedSite k a ha)
  let C := g.toEquiv '' solid k
  let raw (i : Fin 3) := flat (endpoint g ha i)-flat O
  let sup (i : Fin 3) := (placed_support g ha i).choose
  have packet (i : Fin 3) : (∀ v∈radial O C, 0≤sup i v) ∧ 0<sup i (raw i) ∧
      ∀ j, j≠i → sup i (raw j)=0 := (placed_support g ha i).choose_spec
  have base : O∈C := ⟨_,seedSolid ⟨a,ha,rfl⟩,rfl⟩
  have member (i : Fin 3) : endpoint g ha i ∈ C :=
    ⟨_,seedSolid ⟨_,(next_mem ha i).1,rfl⟩,rfl⟩
  have nz (i) : raw i≠0 := by intro z; have h := (packet i).2.1; rw [z,map_zero] at h; exact h.false
  let dir (i : Fin 3) := ‖raw i‖⁻¹ • raw i
  have tipUnit (i) : ‖dir i‖=1 := by
    simp [dir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),(norm_ne_zero_iff.mpr (nz i))]
  have plus (i) : 0<sup i (dir i) := by
    rw [show dir i=‖raw i‖⁻¹ • raw i from rfl,map_smul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (nz i))) (packet i).2.1
  have off (i j) (h : j≠i) : sup i (dir j)=0 := by simp [dir,(packet i).2.2 j h]
  have extract (i : Fin 3) (w : Fin 3→ℝ) :
      sup i (∑ j, w j • dir j) = w i * sup i (dir i) := by
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_eq_single i (fun j _ h => by rw [off i j h,mul_zero]) (by simp)
  have indep : LinearIndependent ℝ dir := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    have h := extract i w
    rw [hw,map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (plus i).ne'
  let B := basisOfLinearIndependentOfCardEqFinrank indep (by simp [Fintype.card_fin,Module.finrank_prod,Triple])
  have basis_dir (i : Fin 3) : B i=dir i := by simp [B]
  have inside (i) : dir i∈radial O C := by
    apply radial_smul base _ (inv_nonneg.mpr (norm_nonneg _))
    refine ⟨1,by norm_num,?_⟩
    simpa [raw] using mem_image_of_mem flat (member i)
  refine ⟨⟨B,endpoint g ha,⟨g,a,ha,rfl,rfl,fun _ => rfl⟩,?_,fun i => basis_dir i,fun i => (congrArg norm (basis_dir i)).trans (tipUnit i),?_⟩⟩
  · intro i
    refine ⟨⟨g,rfl,_,⟨_,(next_mem ha i).1,rfl⟩,rfl⟩,?_⟩
    exact (g.metric _ _).trans ((edge_iff_distance _ ha (next_mem ha i).1).mp (next_mem ha i).2)
  · intro v
    have decom : (∑ i, (B.repr v i) • dir i)=v := by
      simp_rw [←basis_dir]; exact B.sum_repr v
    constructor
    · intro hv i
      have on := extract i (fun j => B.repr v j)
      rw [decom] at on
      exact nonneg_of_mul_nonneg_left (on ▸ (packet i).1 v hv) (plus i)
    · intro pos
      have elem (i : Fin 3) := radial_smul base (inside i) (pos i)
      have conv : Convex ℝ (flat '' C) := copy_convex (k:=k) (g:=g) rfl
      rw [←decom,Fin.sum_univ_three]
      exact radial_add base conv (radial_add base conv (elem 0) (elem 1)) (elem 2)

#print axioms actual_tripod
end
end FreeInventory.Klein
