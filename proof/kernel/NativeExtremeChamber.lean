import NativeEquatorInterpolation

/-! A maximal failed chamber supplies a central sign arrangement in the
interior. Every upper or tangent regular direction already succeeds. -/
namespace SquareHex.Sweep
open Set
noncomputable section
variable {I : Type*} [Fintype I]

def region (K : Set E) (f : I → E →ᵃ[ℝ] ℝ) (s : I → Bool) :=
  SquareHex.Zone.positive K (fun i => SquareHex.Zone.oriented (s i) (f i))

def germ (f : I → E →ᵃ[ℝ] ℝ) (p d : E) (i : I) :=
  decide (0 < if f i p=0 then (f i).linear d else f i p)

def regularAt (f : I → E →ᵃ[ℝ] ℝ) (p d : E) := ∀ i, f i p=0 → (f i).linear d≠0

/-- A regular tangent direction at an interior observer is attained by a true strict chamber. -/
theorem onRay (f : I → E →ᵃ[ℝ] ℝ) {K : Set E} {p : E} (inside : p∈interior K)
    (d : E) (reg : regularAt f p d) :
    ∃ t : ℝ, 0<t ∧ t • d + p ∈ region (interior K) f (germ f p d) := by
  let J := {i : I // f i p ≠ 0}
  let g i := SquareHex.Zone.oriented (germ f p d i) (f i)
  let U := interior K ∩ ⋂ j : J, {x | 0<g j.val x}
  have op : IsOpen U := isOpen_interior.inter (isOpen_iInter_of_finite (fun j : J =>
    isOpen_lt continuous_const (g j.val).continuous_of_finiteDimensional))
  have mem : p∈U := ⟨inside,mem_iInter.mpr (fun j => by
    rcases lt_or_gt_of_ne j.property with n|q
    · simp [g,germ,j.property,SquareHex.Zone.oriented,n,n.not_gt]
    · simp [g,germ,j.property,SquareHex.Zone.oriented,q])⟩
  have cl := segment_subset_closure_openSegment (left_mem_segment ℝ p (d+p))
  obtain ⟨z,zu,zs⟩ := mem_closure_iff.mp cl U op mem
  obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ p (d+p) ▸ zs
  have eq : AffineMap.lineMap p (d+p) t=t • d+p := by
    rw [AffineMap.lineMap_apply_module]; module
  rw [eq] at zu
  refine ⟨t,ht.1,zu.1,?_⟩
  intro i
  by_cases h : f i p=0
  · have id : f i (t • d+p)=t*(f i).linear d := by
      change f i (t • d +ᵥ p)=_
      rw [AffineMap.map_vadd,h,map_smul]; simp
    rcases lt_or_gt_of_ne (reg i h) with n|q
    · simp [germ,h,SquareHex.Zone.oriented,n.not_gt,id,mul_neg_of_pos_of_neg ht.1 n]
    · simp [germ,h,SquareHex.Zone.oriented,q,id,mul_pos ht.1 q]
  · exact mem_iInter.mp zu.2 (⟨i,h⟩ : J)

/-- The boundary exclusion is required only for feasible chamber
closures. The conclusion produces the failed direction and tests all
regular directions in the closed upper hemisphere of the chosen height. -/
theorem extreme {K : Set E} (compact : IsCompact K) (cv : Convex ℝ K)
    (f : I → E →ᵃ[ℝ] ℝ) (bad : (I → Bool) → Prop)
    (boundary : ∀ s, (region K f s).Nonempty → bad s → closure (region K f s) ⊆ interior K)
    (failure : ∃ s, (region K f s).Nonempty ∧ bad s)
    (h : E →ₗ[ℝ] ℝ) (rises : ∃ e, 0<h e) :
    ∃ p ∈ interior K, ∃ d, regularAt f p d ∧ bad (germ f p d) ∧
      ∀ e, regularAt f p e → 0≤h e → ¬bad (germ f p e) := by
  classical
  let J := {s : I → Bool // (region K f s).Nonempty ∧ bad s}
  let D := ⋃ j : J, closure (region K f j.val)
  have hc : IsCompact D := isCompact_iUnion (fun j : J => compact.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ hz => hz.1) compact.isClosed))
  obtain ⟨s,hs,hb⟩ := failure
  obtain ⟨a,ha⟩ := hs
  have ne : D.Nonempty := ⟨a,mem_iUnion.mpr ⟨(⟨s,⟨a,ha⟩,hb⟩ : J),subset_closure ha⟩⟩
  obtain ⟨p,hp,maximal⟩ := hc.exists_isMaxOn ne h.continuous_of_finiteDimensional.continuousOn
  obtain ⟨j,jp⟩ := mem_iUnion.mp hp
  have ip := boundary j.val j.property.1 j.property.2 jp
  obtain ⟨y,hy⟩ := j.property.1
  have diff (i) : (f i).linear (y-p)=f i y-f i p := (f i).linearMap_vsub y p
  have g : regularAt f p (y-p) := by
    intro i z
    have strict := hy.2 i
    rw [diff,z,sub_zero]
    cases v : j.val i <;> simp [SquareHex.Zone.oriented,v] at strict <;> linarith
  have weak : p∈SquareHex.Zone.weak K (fun i => SquareHex.Zone.oriented (j.val i) (f i)) := by
    rw [←SquareHex.Zone.chamber_closure compact.isClosed cv _ j.property.1]; exact jp
  have js : germ f p (y-p)=j.val := by
    funext i
    have st := hy.2 i
    have w := weak.2 i
    cases v : j.val i <;> by_cases z : f i p=0 <;>
      simp [germ,z,diff,v,SquareHex.Zone.oriented] at st w ⊢ <;> first | assumption | exact w.lt_of_ne (Ne.symm z) | linarith
  refine ⟨p,ip,y-p,g,js ▸ j.property.2,?_⟩
  intro e rg pos failed
  let sig := germ f p e
  let J0 := {i : I // f i p=0}
  let U := ⋂ i : J0, {z | 0 < SquareHex.Zone.oriented (sig i.val) (f i.val).linear.toAffineMap z}
  have op : IsOpen U := isOpen_iInter_of_finite (fun i : J0 => isOpen_lt continuous_const
    (SquareHex.Zone.oriented (sig i.val) (f i.val).linear.toAffineMap).continuous_of_finiteDimensional)
  have eu : e∈U := mem_iInter.mpr (fun i => by
    rcases lt_or_gt_of_ne (rg i.val i.property) with n|q
    · simp [sig,germ,i.property,SquareHex.Zone.oriented,n.not_gt,n]
    · simp [sig,germ,i.property,SquareHex.Zone.oriented,q])
  obtain ⟨u,hu⟩ := rises
  have cl := segment_subset_closure_openSegment (left_mem_segment ℝ e (u+e))
  obtain ⟨z,zU,zs⟩ := mem_closure_iff.mp cl U op eu
  obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ e (u+e) ▸ zs
  let z := AffineMap.lineMap e (u+e) t
  have up : 0<h z := by
    have eq : z=t • u+e := by dsimp [z]; rw [AffineMap.lineMap_apply_module]; module
    rw [eq,map_add,map_smul]; exact add_pos_of_pos_of_nonneg (mul_pos ht.1 hu) pos
  have zz (i) (a : f i p=0) : 0 < SquareHex.Zone.oriented (sig i) (f i).linear.toAffineMap z :=
    mem_iInter.mp zU (⟨i,a⟩ : J0)
  have rz : regularAt f p z := by
    intro i a
    have b := zz i a
    cases eq : sig i <;> simp [SquareHex.Zone.oriented,eq] at b <;> linarith
  have ez : germ f p z = sig := by
    funext i; by_cases a : f i p=0
    · have b := zz i a
      cases eq : sig i <;> simp [SquareHex.Zone.oriented,eq,germ,a] at b ⊢ <;> linarith
    · simp [sig,germ,a]
  obtain ⟨v,vp,vg⟩ := onRay f ip z rz
  have r : v • z+p ∈ region K f sig := ⟨interior_subset vg.1,ez ▸ vg.2⟩
  have le : h (v • z+p) ≤ h p := maximal (mem_iUnion.mpr ⟨(⟨sig,⟨_,r⟩,failed⟩ : J),subset_closure r⟩)
  rw [map_add,map_smul] at le
  change v*h z+h p≤h p at le
  linarith only [le,mul_pos vp up]

end
end SquareHex.Sweep
#print axioms SquareHex.Sweep.extreme
