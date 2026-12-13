import NativeLiftedSupportRecovery
import GeometricMotionOrientation

/-! Recovery inside one native cell using metric data in the released Klein model. -/
namespace SquareHex.KleinNearest
open Set Census.Geometry Census.Geometry.Orientation SquareHex.LiftedSupport
noncomputable section

/-- Unlabelled sites attaining the minimum hyperbolic distance from an observer. -/
def nearest (S : Set Point) (c : Point) : Set Point :=
  {p | p ∈ S ∧ ∀ z ∈ S, pairing c p ≤ pairing c z}

def maximalNearest (S : Set Point) : Set (Set Point) :=
  {A | (∃ c, A = nearest S c) ∧ ∀ d, A ⊆ nearest S d → nearest S d ⊆ A}

private def height (z : Triple) := Real.sqrt (1-7*(vec z).dot (vec z))

private def plane (c : Point) (r : ℝ) : Triple →ᵃ[ℝ] ℝ where
  toFun z := (1-7*c.val.dot (vec z))/(radius c*r)
  linear := {
    toFun := fun z => (-7*c.val.dot (vec z))/(radius c*r)
    map_add' := by intros; simp [vec,V.dot,div_eq_mul_inv];ring
    map_smul' := by intros; simp [vec,V.dot,div_eq_mul_inv];ring }
  map_vadd' := by intros; simp [vec,V.dot,div_eq_mul_inv];ring

private theorem plane_read (c p : Point) (r : ℝ) :
    plane c r (flat p)=radius p*pairing c p/r := by
  change (1-7*c.val.dot p.val)/(radius c*r)=_
  rw [pairing]
  field_simp [(radius_pos p).ne',(radius_pos c).ne']

private theorem pairing_pos (c p : Point) : 0 < pairing c p :=
  div_pos (Census.ChamberNearest.Klein.mixedPositive _ _) (mul_pos (radius_pos _) (radius_pos _))

private theorem supports_nearest {S : Set Point} (fin : S.Finite) (ne : S.Nonempty) (c : Point) :
    ∃ f, supports (flat '' S) height f ∧ contact (flat '' S) height f = flat '' nearest S c := by
  classical
  obtain ⟨p,hp,least⟩ := fin.toFinset.exists_min_image (pairing c) (fin.toFinset_nonempty.mpr ne)
  let r := pairing c p
  have hr : 0<r := pairing_pos _ _
  have base : p∈S := fin.mem_toFinset.mp hp
  have minval (z) (hz : z∈S) : r ≤ pairing c z := least z (fin.mem_toFinset.mpr hz)
  have value (z : Point) : height (flat z) = radius z := rfl
  refine ⟨plane c r,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [value,plane_read,le_div_iff₀ hr]
    exact mul_le_mul_of_nonneg_left (minval z hz) (radius_pos z).le
  · ext x;constructor
    · rintro ⟨⟨z,hz,rfl⟩,e⟩
      rw [value,plane_read,div_eq_iff hr.ne'] at e
      have v : pairing c z=r := mul_left_cancel₀ (radius_pos z).ne' e
      exact ⟨z,⟨hz,fun y hy=>v ▸ minval y hy⟩,rfl⟩
    · rintro ⟨z,⟨hz,low⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,by rw [value,plane_read,le_antisymm (low p base) (minval z hz),mul_div_cancel_right₀ _ hr.ne']⟩

/-- A finite cell's intrinsic maximal nearest sets are exactly the site
sets of any covering by full-dimensional empty-circumsphere polytopes.
Observers for competing nearest sets range over the entire Klein ball. -/
theorem native_vertex_sets {I : Type*} {S : Set Point} (fin : S.Finite) (ne : S.Nonempty)
    (center : I → Point)
    (full : ∀ i,(interior (convexHull ℝ (flat '' nearest S (center i)))).Nonempty)
    (cover : convexHull ℝ (flat '' S) ⊆ ⋃ i, convexHull ℝ (flat '' nearest S (center i))) :
    range (fun i=>nearest S (center i))=maximalNearest S := by
  classical
  choose f valid sites using supports_nearest fin ne
  have cell_eq (c) : cell (flat '' S) height (f c)=convexHull ℝ (flat '' nearest S c) :=
    congrArg (convexHull ℝ) (sites c)
  have liftSub {A B : Set Point} (h : flat '' A ⊆ flat '' B) : A⊆B := by
    intro a ha;obtain ⟨b,hb,e⟩:=h (mem_image_of_mem flat ha);exact flat_inj e ▸ hb
  ext B;constructor
  · rintro ⟨i,rfl⟩;refine ⟨⟨center i,rfl⟩,?_⟩
    intro d incl
    obtain ⟨x,hx⟩:=full i
    have mem : x∈cell (flat '' S) height (f d) := by
      rw [cell_eq];exact convexHull_mono (image_mono incl) (interior_subset hx)
    have e:=roof_unique (valid (center i)) (valid d) ((cell_eq _).symm ▸ hx) mem
    apply liftSub
    rw [←sites,←sites,e]
  · rintro ⟨⟨c,rfl⟩,maximal⟩
    obtain ⟨v,hv⟩:=fin.toFinset.exists_min_image (pairing c) (fin.toFinset_nonempty.mpr ne)
    have n : (contact (flat '' S) height (f c)).Nonempty := by
      rw [sites]
      obtain ⟨hv,hmin⟩:=hv
      exact ⟨flat v,v,⟨fin.mem_toFinset.mp hv,fun z hz=>hmin z (fin.mem_toFinset.mpr hz)⟩,rfl⟩
    have covered : convexHull ℝ (flat '' S) ⊆ ⋃ i, cell (flat '' S) height (f (center i)) := by
      simpa only [cell_eq] using cover
    obtain ⟨i,inc⟩:=contact_cofinal (fin.image flat) (fun i=>f (center i)) (fun i=>valid _) covered (valid c) n
    rw [sites,sites] at inc
    exact ⟨i,(maximal _ (liftSub inc)).antisymm (liftSub inc)⟩

theorem move_nearest (g : Motion) (S : Set Point) (c : Point) :
    g.toEquiv '' nearest S c = nearest (g.toEquiv '' S) (g.toEquiv c) := by
  ext z;constructor
  · rintro ⟨p,⟨hp,lo⟩,rfl⟩
    refine ⟨mem_image_of_mem _ hp,?_⟩
    rintro _ ⟨q,hq,rfl⟩;simpa only [pairing_motion] using lo q hq
  · rintro ⟨⟨q,hq,rfl⟩,lo⟩
    refine ⟨q,⟨hq,?_⟩,rfl⟩
    intro y hy;simpa only [pairing_motion] using lo _ (mem_image_of_mem _ hy)

end
end SquareHex.KleinNearest
#print axioms SquareHex.KleinNearest.native_vertex_sets
#print axioms SquareHex.KleinNearest.move_nearest
