import E01JoinedFacetPrelude

namespace SquareHex.MixedMoves.Marked.NativeWalls
open Set Topology Census Census.Projective Census.Geometry Census.Geometry.Orientation
open SquareHex.NativeSites SquareHex.NativeBelt SquareHex.NativeSites.Physical
open FreeInventory.Variable.Polygon KleinFans Template Internal
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section

private theorem slide (L : Triple →ᵃ[ℝ] ℝ) (t : ℝ) (y c p : Triple) :
    L (t • (y-c)+p)=t*(L y-L c)+L p := by
  rw [congrFun L.decomp (t • (y-c)+p),congrFun L.decomp y,congrFun L.decomp c,congrFun L.decomp p]
  change L.linear (t • (y-c)+p)+L 0=t*((L.linear y+L 0)-(L.linear c+L 0))+(L.linear p+L 0)
  rw [map_add,map_smul,map_sub,smul_eq_mul];ring

/-- A supporting inequality vanishing at the center of a relatively open
facet patch of another proper plane defines exactly the same plane. -/
private theorem same_plane (l w : Triple →ᵃ[ℝ] ℝ) {c : Triple} (lc : l c=0) (wc : w c=0)
    (proper : ∃ z,w z≠0) {U : Set Triple} (op : IsOpen U) (cu : c∈U)
    (side : ∀ v∈U,l v=0 → 0≤w v) : ∀ v,l v=0 ↔ w v=0 := by
  have none {z : Triple} (lz : l z=0) (neg : w z<0) : False := by
    have cl : c∈closure (openSegment ℝ c z) := segment_subset_closure_openSegment (left_mem_segment ..)
    obtain ⟨y,uy,seg⟩:=mem_closure_iff.mp cl U op cu
    obtain ⟨t,ht,rfl⟩:=openSegment_eq_image_lineMap ℝ c z ▸ seg
    have neg2 : w (AffineMap.lineMap c z t)<0 := by
      simpa [AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,wc] using mul_neg_of_pos_of_neg ht.1 neg
    apply neg2.not_ge (side _ uy ?_)
    simp [AffineMap.apply_lineMap,lc,lz]
  have inc (v) (lv : l v=0) : w v=0 := by
    rcases lt_trichotomy (w v) 0 with n|eq|p
    · exact False.elim (none lv n)
    · exact eq
    · apply False.elim
      apply none (z:=(-1:ℝ) • (v-c)+c)
      · rw [slide,lv,lc];ring
      · rw [slide,wc];linarith
  intro v;refine ⟨inc v,?_⟩;intro wv
  by_contra lv
  obtain ⟨u,mu⟩:=proper
  let t := -(l u)/(l v)
  have lzero : l (t • (v-c)+u)=0 := by rw [slide,lc,sub_zero];dsimp [t];field_simp;ring
  have z:=inc _ lzero
  exact mu (by simpa [slide,wv,wc] using z)

variable {S : Type*} [Finite S] {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
theorem all_facet_planes (packets : ∀ a r,Nonempty (Packet b T a r)) {m : S→Bool}
    (sym : erasedSymmetric (V:=T) m) (walls : supportedCuts (s:=s) (ok:=ok) m)
    (x : FlagLabel T s ok) (finite : {y | cluster m x y}.Finite) {l : R4} (fac : FacetPlane (region m x) l) :
    ∃ y : FlagLabel T s ok,cluster m x y ∧ m y.val.1=false ∧
      ∀ v,affineRow l v=0 ↔ (atLabel y).form 3 (sectionMap v)=0 := by
  classical
  obtain ⟨sup,⟨away,plus⟩,c,lc,U,op,cu,patch⟩:=fac
  let C := {y : FlagLabel T s ok // cluster m x y}
  letI : Finite C := finite
  let F := {y : C // m y.val.val.1=false}
  let w (i : F) := ((atLabel i.val.val).form 3).toAffineMap.comp sectionMap
  have desc (z) : z∈region m x ↔ ∀ i : F,0≤w i z := by
    rw [retained_halfspaces packets sym walls x finite];exact
      ⟨fun h i=>h _ i.val.property i.property,fun h y path off=>h ⟨⟨y,path⟩,off⟩⟩
  have inC := (desc c).mp (patch c cu lc)
  obtain ⟨i,wi⟩ : ∃ i : F,w i c=0 := by
    by_contra! strict
    let G := ⋂ i : F,(w i) ⁻¹' Ioi 0
    have inside : c∈G := mem_iInter.mpr (fun i=>lt_of_le_of_ne (inC i) (Ne.symm (strict i)))
    have opG : IsOpen G := isOpen_iInter_of_finite (fun i=>isOpen_Ioi.preimage (w i).continuous_of_finiteDimensional)
    have inc : G⊆region m x := fun z hz=>(desc z).mpr (fun i=>(show 0<w i z from mem_iInter.mp hz i).le)
    have ic:=interior_mono inc (opG.interior_eq.symm ▸ inside)
    have lt:=Canonical.ConvexRegions.strict_inside_support (-(affineRow l)) ic (fun z h=>neg_nonneg.mpr (sup z h)) (neg_lt_zero.mpr plus)
    exact lt.ne' (by change -(affineRow l c)=0;rw [lc,neg_zero])
  refine ⟨i.val.val,i.val.property,i.property,same_plane (affineRow l) (w i) lc wi ?_ op cu ?_⟩
  · let y:=(registered b T s ok).cross i.val.val 3
    refine ⟨Tetra.normalize ((atLabel y).ray 3),ne_of_lt ?_⟩
    change (atLabel i.val.val).form 3 (sectionMap _)<0
    rw [Tetra.at_normalize ((atLabel y).time 3).ne',map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr ((atLabel y).time 3)) (contact i.val.val 3).other
  · intro v hv on;exact (desc v).mp (patch v hv on) i
end
end SquareHex.MixedMoves.Marked.NativeWalls
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.all_facet_planes
