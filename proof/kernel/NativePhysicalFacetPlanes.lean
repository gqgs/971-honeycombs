import NativeCanonicalCells

/-! Removing redundant halfspaces from a full-dimensional Klein polyhedron
reveals a relative open plane patch on every remaining supporting row.
The statement allows repeated, constant, and lower-dimensional contacts
in the original presentation. -/
namespace SquareHex.NativeSites.Physical
open Set Census Census.Projective Census.Geometry FreeInventory.Variable.Polygon
open SquareHex.NativeBelt SquareHex.Section
noncomputable section

def halfspaceBody (S : Finset R4) : Set Triple := {x | ∀ l∈S,affineRow l x≤0}

/-- A genuine supporting plane: its intersection with the body contains
a relatively open plane patch and the plane has a nonempty exterior side. -/
def FacetPlane (K : Set Triple) (l : R4) :=
  (∀ x∈K,affineRow l x≤0) ∧ (∃ y,0<affineRow l y) ∧
  ∃ x,affineRow l x=0 ∧ ∃ U : Set Triple,IsOpen U ∧ x∈U ∧
    ∀ z∈U,affineRow l z=0 → z∈K

private theorem strict_at {K : Set Triple} {o : Triple} (inside : o∈interior K)
    (l : R4) (le : ∀ x∈K,affineRow l x≤0) {w : Triple} (out : 0<affineRow l w) :
    affineRow l o<0 := by
  apply lt_of_le_of_ne (le _ (interior_subset inside))
  intro active
  have cl : o∈closure (openSegment ℝ o w) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ o w)
  obtain ⟨z,hz,seg⟩ := mem_closure_iff.mp cl _ isOpen_interior inside
  obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ o w ▸ seg
  have h := le _ (interior_subset hz)
  rw [(affineRow l).apply_lineMap,AffineMap.lineMap_apply_ring,active,mul_zero,zero_add] at h
  exact (mul_pos ht.1 out).not_ge h

theorem irredundant_planes (S : Finset R4) {o : Triple} (inside : o∈interior (halfspaceBody S)) :
    ∃ T : Finset R4,T⊆S ∧ halfspaceBody T=halfspaceBody S ∧
      ∀ l∈T,FacetPlane (halfspaceBody S) l ∧ affineRow l o<0 := by
  classical
  let choices := S.powerset.filter (fun T=>halfspaceBody T=halfspaceBody S)
  have allowed (T : Finset R4) : T∈choices ↔ T⊆S ∧ halfspaceBody T=halfspaceBody S := by
    simp [choices]
  obtain ⟨T,mem,minimal⟩ := choices.exists_min_image Finset.card ⟨S,(allowed _).mpr ⟨Subset.rfl,rfl⟩⟩
  obtain ⟨sub,eq⟩ := (allowed _).mp mem
  have witness (l : R4) (hl : l∈T) : ∃ y, (∀ j∈T,j≠l → affineRow j y≤0) ∧ 0<affineRow l y := by
    by_contra! no
    have same : halfspaceBody (T.erase l)=halfspaceBody S := by
      rw [←eq]; ext y; constructor
      · intro hy j hj
        by_cases e : j=l
        · subst j
          exact no y (fun j hj ne=>hy j (Finset.mem_erase.mpr ⟨ne,hj⟩))
        · exact hy _ (Finset.mem_erase.mpr ⟨e,hj⟩)
      · intro hy j hj; exact hy _ (Finset.mem_of_mem_erase hj)
    have small := minimal _ ((allowed _).mpr ⟨(Finset.erase_subset ..).trans sub,same⟩)
    exact (Finset.card_erase_lt_of_mem hl).not_ge small
  have le (l : R4) (hl : l∈T) : ∀ x∈halfspaceBody S,affineRow l x≤0 :=
    fun x hx=>hx l (sub hl)
  have strict (l : R4) (hl : l∈T) : affineRow l o<0 := by
    obtain ⟨w,_,hw⟩ := witness l hl; exact strict_at inside l (le l hl) hw
  refine ⟨T,sub,eq,?_⟩
  intro l hl
  refine ⟨⟨le l hl,?_,?_⟩,strict l hl⟩
  · obtain ⟨w,_,hw⟩ := witness l hl; exact ⟨w,hw⟩
  · obtain ⟨y,other,pos⟩ := witness l hl
    let a := affineRow l
    have neg : a o<0 := strict l hl
    let t := -(a o)/(a y-a o)
    have den : 0<a y-a o := sub_pos.mpr (neg.trans pos)
    have lo : 0<t := div_pos (neg_pos.mpr neg) den
    have hi : t<1 := (div_lt_one den).mpr (by change -(a o)<a y-a o; linarith only [pos,neg])
    let c := AffineMap.lineMap o y t
    have zero : a c=0 := by
      rw [show a c=_ from a.apply_lineMap o y t,AffineMap.lineMap_apply_ring]
      have e : t*(a y-a o)= -(a o) := div_mul_cancel₀ _ den.ne'
      linarith only [e]
    let U := ⋂ j : ↥(T.erase l),{z : Triple | affineRow j.val z<0}
    have cu : c∈U := by
      apply mem_iInter.mpr
      intro j
      obtain ⟨ne,inT⟩ := Finset.mem_erase.mp j.property
      change affineRow j.val (AffineMap.lineMap o y t)<0
      rw [(affineRow j.val).apply_lineMap,AffineMap.lineMap_apply_ring]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hi) (strict _ inT))
        (mul_nonpos_of_nonneg_of_nonpos lo.le (other _ inT ne))
    refine ⟨c,zero,U,isOpen_iInter_of_finite (fun j=>isOpen_lt (affineRow j.val).continuous_of_finiteDimensional continuous_const),cu,?_⟩
    intro z hz active
    rw [←eq]; intro j hj
    by_cases e : j=l
    · rw [e,active]
    · exact (show affineRow j z<0 from mem_iInter.mp hz ⟨j,Finset.mem_erase.mpr ⟨e,hj⟩⟩).le

end
end SquareHex.NativeSites.Physical
#print axioms SquareHex.NativeSites.Physical.irredundant_planes
