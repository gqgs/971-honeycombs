import NativeDevelopedSeparation
import NativePhysicalPresentation

namespace SquareHex.MixedMoves.Marked.NativeWalls
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation
open SquareHex.NativeSites SquareHex.NativeBelt SquareHex.NativeSites.Physical
open FreeInventory.Variable.Polygon KleinFans Template Internal SquareHex.Patch
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section

private theorem side_nonnegative {I : Type*} (P : I→Tetra) (t : I) (r : I4) (x : Triple) :
    0≤sideValue (rows P) t (facet P t r) x ↔ 0≤(P t).form r (sectionMap x) := by
  obtain ⟨a,nz,eq⟩:=factor P t r
  have s : (rows P).side t (facet P t r)=decide (0<a) := by
    change decide (_<_) =_
    rw [eq,LinearMap.smul_apply,(P t).evaluate,one_mul,smul_eq_mul]
    simp [(P t).positive]
  unfold sideValue SquareHex.Zone.oriented
  rw [s]
  change (0≤(if decide (0<a) then (refRow P _).toAffineMap.comp sectionMap
    else -((refRow P _).toAffineMap.comp sectionMap)) x) ↔ _
  rw [eq]
  by_cases pos : 0<a
  · simp [pos]
  · have neg : a<0 := lt_of_le_of_ne (not_lt.mp pos) nz
    simp [pos]
    exact ⟨fun le=>by by_contra! n;exact (not_lt_of_ge le) (mul_pos_of_neg_of_neg neg n),
      mul_nonpos_of_nonpos_of_nonneg neg.le⟩

private theorem as_row (l : Triple →ᵃ[ℝ] ℝ) : ∃ r : R4, affineRow r=l := by
  let x : Triple := (1,0,0)
  let y : Triple := (0,1,0)
  let z : Triple := (0,0,1)
  refine ⟨four (l.linear x) (l.linear y) (l.linear z) (l 0),?_⟩
  ext v
  have e : v=v.1 • x+v.2.1 • y+v.2.2 • z := by ext <;> simp [x,y,z]
  have lin := congrArg l.linear e
  simp only [map_add,map_smul,smul_eq_mul] at lin
  have val : l v=l.linear v+l 0 := congrFun l.decomp v
  dsimp [affineRow,four]; linarith only [lin,val]

variable {S : Type*} [Finite S] {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
local notation "A" => registered b T s ok

/-- Every external rank-three wall in the finite lifted component is retained.
Its actual inward halfspace, over all such flags, cuts out the entire body. -/
theorem retained_halfspaces (packets : ∀ a r,Nonempty (Packet b T a r)) {m : S→Bool}
    (sym : erasedSymmetric (V:=T) m) (walls : supportedCuts (s:=s) (ok:=ok) m)
    (x : FlagLabel T s ok) (finite : {y | cluster m x y}.Finite) :
    region m x={z | ∀ y : FlagLabel T s ok,cluster m x y → m y.val.1=false →
      0≤(atLabel y).form 3 (sectionMap z)} := by
  classical
  let C := {y : FlagLabel T s ok // cluster m x y}
  letI : Finite C := finite
  let P (t : C) := atLabel t.val
  let K := {z | ∀ y : FlagLabel T s ok,cluster m x y → m y.val.1=false → 0≤(atLabel y).form 3 (sectionMap z)}
  have body_eq : body (rows P)=region m x := by
    ext v
    constructor
    · intro hv;obtain ⟨t,h⟩:=mem_iUnion.mp hv
      exact contains_cut m t.property ((geometric_atom P t) ▸ h)
    · rintro ⟨p,⟨y,path,hy⟩,rfl⟩
      exact mem_iUnion.mpr ⟨(⟨y,path⟩:C),(geometric_atom P _).symm ▸ ((domain_label y p).mp hy)⟩
  have sub : region m x⊆K := by
    intro z hz y path off
    obtain ⟨q,hq,rfl⟩:=(same_region packets sym path) ▸ hz
    exact walls y off q hq
  let F := {y : C // m y.val.val.1=false}
  let l (i : F) := ((P i.val).form 3).toAffineMap.comp sectionMap
  have desc : K=⋂ i : F,l i ⁻¹' Ici 0 := by
    ext z
    exact ⟨fun hz=>mem_iInter.mpr (fun i=>hz _ i.val.property i.property),
      fun hz y path off=>mem_iInter.mp hz (⟨⟨y,path⟩,off⟩ : F)⟩
  have cv : Convex ℝ K := desc ▸ convex_iInter (fun i=>(convex_Ici (0:ℝ)).affine_preimage (l i))
  change region m x=K
  refine sub.antisymm (body_eq ▸ covers_region (rows P) K cv ?_ (KleinFans.proper P) (KleinFans.distinct P) ?_)
  · obtain ⟨v,hv⟩:=region_full m x
    exact ⟨v,body_eq.symm ▸ hv,interior_mono sub hv⟩
  · rintro t _ ⟨r,rfl⟩
    by_cases allow : r≠3 ∨ m t.val.val.1=true
    · right
      let n : C := ⟨(A).cross t.val r,t.property.tail ⟨r,rfl,allow⟩⟩
      have seam : (P t).Across (P n) r := contact t.val r
      obtain ⟨eq,opp⟩:=across_rows P t n r seam
      refine ⟨n,⟨r,eq.symm⟩,opp,?_⟩
      intro w hw on
      rw [geometric_atom] at hw ⊢
      exact seam.panel hw ((wall_zero P t r w).mp on)
    · left
      push_neg at allow
      obtain ⟨rfl,off⟩:=allow
      intro z hz
      apply (side_nonnegative P t 3 z).mpr
      exact hz t.val t.property (by simpa using off)

theorem finite_halfspaces (packets : ∀ a r,Nonempty (Packet b T a r)) {m : S→Bool}
    (sym : erasedSymmetric (V:=T) m) (walls : supportedCuts (s:=s) (ok:=ok) m)
    (x : FlagLabel T s ok) (finite : {y | cluster m x y}.Finite) :
    ∃ H : Finset R4,halfspaceBody H=region m x := by
  classical
  let C := {y : FlagLabel T s ok // cluster m x y}
  letI : Finite C := finite
  let F := {y : C // m y.val.val.1=false}
  let l (i : F) := -((atLabel i.val.val).form 3).toAffineMap.comp sectionMap
  let row (i : F) := (as_row (l i)).choose
  have eq (i : F) : affineRow (row i)=l i := (as_row (l i)).choose_spec
  refine ⟨(finite_range row).toFinset,?_⟩
  rw [retained_halfspaces packets sym walls x finite]
  ext z
  constructor
  · intro hz y path off
    let i : F := ⟨⟨y,path⟩,off⟩
    have h:=hz (row i) ((finite_range row).mem_toFinset.mpr (mem_range_self i))
    rw [eq] at h
    exact neg_nonpos.mp h
  · intro hz v hv
    obtain ⟨i,rfl⟩:=(finite_range row).mem_toFinset.mp hv
    rw [eq];exact neg_nonpos.mpr (hz i.val.val i.val.property i.property)
end
end SquareHex.MixedMoves.Marked.NativeWalls
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.retained_halfspaces
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.finite_halfspaces
