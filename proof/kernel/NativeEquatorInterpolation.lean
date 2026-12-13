import KleinPatchCoverage
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Exact equatorial interpolation for a central arrangement in three
dimensions. Parallel walls and coincident thresholds are allowed. -/
namespace SquareHex.Sweep
open Set
noncomputable section
variable {I : Type*} [Fintype I]

def pol (x : ℝ) : ℝ := if 0<x then 1 else -1
theorem pol_neg {x : ℝ} (h : x≠0) : pol (-x) = -pol x := by
  rcases lt_or_gt_of_ne h with n|p
  · simp [pol,n.not_gt,n]
  · simp [pol,p,p.not_gt]
theorem pol_mul {x y : ℝ} (hx : x≠0) (hy : y≠0) : pol (x*y)=pol x*pol y := by
  rcases lt_or_gt_of_ne hx with n|p <;> rcases lt_or_gt_of_ne hy with m|q
  · simp [pol,n.not_gt,m.not_gt,mul_pos_of_neg_of_neg n m]
  · simp [pol,n.not_gt,q,(mul_neg_of_neg_of_pos n q).not_gt]
  · simp [pol,p,m.not_gt,(mul_neg_of_pos_of_neg p m).not_gt]
  · simp [pol,p,q,mul_pos p q]

/-- If every regular threshold sample vanishes, so does every
reweighting constant on each equal-threshold fiber. -/
theorem threshold (r a : I → ℝ) (samples : ∀ t, (∀ i, r i≠t) → ∑ i, pol (r i-t)*a i=0)
    (v : I → ℝ) (consistent : ∀ i j, r i=r j → v i=v j) : ∑ i, v i*a i=0 := by
  classical
  have fiber (u : ℝ) : (∑ i, if r i=u then a i else 0)=0 := by
    let nb (i : I) : Set ℝ := if r i<u then Ioi (r i) else if u<r i then Iio (r i) else univ
    have op : IsOpen (⋂ i, nb i) := isOpen_iInter_of_finite (fun i => by
      dsimp [nb]; split_ifs <;> first | exact isOpen_Iio | exact isOpen_Ioi | exact isOpen_univ)
    have hu : u∈⋂ i, nb i := mem_iInter.mpr (fun i => by dsimp [nb]; split_ifs <;> simp_all)
    obtain ⟨e,ep,ball⟩ := Metric.isOpen_iff.mp op u hu
    let l := u-e/2
    let h := u+e/2
    have lo : l<u := by dsimp [l]; linarith
    have hi : u<h := by dsimp [h]; linarith
    have low : l ∈ ⋂ i, nb i := ball (by rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr lo)]; dsimp [l]; linarith)
    have high : h ∈ ⋂ i, nb i := ball (by rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hi)]; dsimp [h]; linarith)
    have cut (i) : r i<l ∨ r i=u ∨ h<r i := by
      rcases lt_trichotomy (r i) u with n|eq|p
      · exact Or.inl (by simpa [nb,n] using mem_iInter.mp low i)
      · exact Or.inr (Or.inl eq)
      · exact Or.inr (Or.inr (by simpa [nb,p,p.not_gt] using mem_iInter.mp high i))
    have s1 := samples l (fun i => by rcases cut i with n|e|p <;> linarith)
    have s2 := samples h (fun i => by rcases cut i with n|e|p <;> linarith)
    have eq (i) : pol (r i-l)*a i - pol (r i-h)*a i=2*(if r i=u then a i else 0) := by
      rcases cut i with n|e|p
      · simp [pol,not_lt.mpr (sub_nonpos.mpr n.le),not_lt.mpr (sub_nonpos.mpr (n.trans (lo.trans hi)).le),(n.trans lo).ne]
      · simp [e,pol,sub_pos.mpr lo,not_lt.mpr (sub_nonpos.mpr hi.le)]; ring
      · simp [pol,sub_pos.mpr (by linarith : l<r i),sub_pos.mpr p,(hi.trans p).ne']
    have sums := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => eq i)
    rw [Finset.sum_sub_distrib,s1,s2,←Finset.mul_sum] at sums
    linarith
  let roots := Finset.univ.image r
  have b (t : ℝ) : (∑ i, if r i=t then v i*a i else 0)=0 := by
    by_cases h : ∃ i, r i=t
    · obtain ⟨j,rfl⟩ := h
      have eq (i) : (if r i = r j then v i*a i else 0)=v j*(if r i=r j then a i else 0) := by
        by_cases e : r i=r j <;> simp [e,consistent i j]
      simp_rw [eq]; rw [←Finset.mul_sum,fiber,mul_zero]
    · simp [show ∀ i, r i≠t from not_exists.mp h]
  have id (i) : (∑ t ∈ roots, if r i=t then v i*a i else 0)=v i*a i := by simp [roots]
  calc ∑ i, v i*a i = ∑ i, ∑ t ∈ roots, if r i=t then v i*a i else 0 := Finset.sum_congr rfl (fun i _ => (id i).symm)
       _ = 0 := by rw [Finset.sum_comm]; simp_rw [b]; simp

abbrev E := ℝ × ℝ × ℝ
structure Frame (L : I → E →ₗ[ℝ] ℝ) where
  A : E
  B : E
  height : E →ₗ[ℝ] ℝ
  ha : height A=0
  hb : height B=0
  rises : ∃ x, 0<height x
  regular : ∀ i, L i≠0 → L i B≠0
  separate : ∀ i j, L i A/L i B=L j A/L j B → (L i B)⁻¹ • L i=(L j B)⁻¹ • L j

private theorem generic {J : Type*} [Finite J] (L : J → E →ₗ[ℝ] ℝ) :
    ∃ x, ∀ j, L j≠0 → L j x≠0 := by
  classical
  let w (j : J) : E →ᵃ[ℝ] ℝ := if L j=0 then AffineMap.const ℝ E 1 else (L j).toAffineMap
  have prop (j) : ∃ x, w j x≠0 := by
    by_cases h : L j=0
    · exact ⟨0,by simp [w,h]⟩
    · by_contra! no
      exact h (LinearMap.ext (fun x => by simpa [w,h] using no x))
  obtain ⟨x,_,hx⟩ := SquareHex.Patch.avoid_affine_walls w prop isOpen_univ Set.univ_nonempty
  exact ⟨x,fun j h => by simpa [w,h] using hx j⟩

theorem frame_exists (L : I → E →ₗ[ℝ] ℝ) : Nonempty (Frame L) := by
  classical
  obtain ⟨B,b⟩ := generic L
  let N (i) := (L i B)⁻¹ • L i
  obtain ⟨A,sep⟩ := generic (fun q : I × I => N q.1-N q.2)
  let S : Finset E := {A,B}
  have card : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have less : Submodule.span ℝ (S : Set E)<⊤ := Submodule.lt_top_of_finrank_lt_finrank
    (lt_of_le_of_lt (finrank_span_finset_le_card S) (lt_of_le_of_lt card (by simp [E,Module.finrank_prod])))
  obtain ⟨h,hn,hk⟩ := (Submodule.span ℝ (S : Set E)).exists_le_ker_of_lt_top less
  have up : ∃ x, 0<h x := by
    by_contra! none
    exact hn (LinearMap.ext (fun x => by have n := none (-x); rw [map_neg] at n; exact le_antisymm (none x) (by change 0 ≤ h x; linarith)))
  refine ⟨⟨A,B,h,hk (Submodule.subset_span (by simp [S])),hk (Submodule.subset_span (by simp [S])),up,b,?_⟩⟩
  intro i j eq
  by_contra ne
  have nz := sep (i,j) (sub_ne_zero.mpr ne)
  apply nz
  dsimp [N]; rw [sub_eq_zero]; simpa [div_eq_inv_mul] using eq

omit [Fintype I] in
/-- Vanishing of a linear sign sum on a generic equator detects its
value in every regular spatial direction, for any active subfamily. -/
theorem equator (L : I → E →ₗ[ℝ] ℝ) (F : Frame L) (J : Finset I) (a : I → ℝ)
    (live : ∀ i∈J, L i≠0) (samples : ∀ e, F.height e=0 → (∀ i∈J, L i e≠0) →
      ∑ i ∈ J, pol (L i e)*a i=0) (d : E) (off : ∀ i∈J, L i d≠0) :
    ∑ i ∈ J, pol (L i d)*a i=0 := by
  classical
  let r (i : J) := L i.val F.A/L i.val F.B
  let b (i : J) := pol (L i.val F.B)*a i.val
  let v (i : J) := pol (L i.val d/L i.val F.B)
  have nb (i : J) := F.regular i.val (live _ i.property)
  have ss (t : ℝ) (reg : ∀ i : J, r i≠t) : ∑ i : J, pol (r i-t)*b i=0 := by
    let e := F.A - t • F.B
    have atE (i : J) : L i.val e=(r i-t)*L i.val F.B := by
      simp [e,r]; field_simp [nb i]
    have h := samples e (by simp [e,F.ha,F.hb]) (fun i hi => by
      rw [atE ⟨i,hi⟩]; exact mul_ne_zero (sub_ne_zero.mpr (reg _)) (nb _))
    rw [←Finset.sum_attach] at h
    change (∑ i : J, pol (L i.val e)*a i.val)=0 at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [atE,pol_mul (sub_ne_zero.mpr (reg i)) (nb i)]; dsimp [b]; ring
  have same (i j : J) (h : r i=r j) : v i=v j := by
    have eq := LinearMap.congr_fun (F.separate i.val j.val h) d
    apply congrArg pol
    simpa [div_eq_inv_mul] using eq
  have result := threshold r b ss v same
  rw [←Finset.sum_attach]
  change (∑ i : J, pol (L i.val d)*a i.val)=0
  convert result using 1
  apply Finset.sum_congr rfl
  intro i _
  have h := pol_mul (div_ne_zero (off _ i.property) (nb i)) (nb i)
  rw [div_mul_cancel₀ _ (nb i)] at h
  unfold b v
  rw [h]; ring

end
end SquareHex.Sweep
#print axioms SquareHex.Sweep.frame_exists
#print axioms SquareHex.Sweep.equator
