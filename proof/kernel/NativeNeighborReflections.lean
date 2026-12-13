import NativeDualPartition

/-! Neighboring chamber sites across one intrinsic wall are measured
equal-length pairs exchanged by its Lorentz reflection. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable.Polygon SquareHex.NativeWall
noncomputable section
variable {I : Type*} [Finite I] (C : CellData I)
local instance : Fintype (Walls C) := Fintype.ofFinite _

theorem anchor_independent {a b : Point} (ha : Vertex C a) (hb : Vertex C b) :
    chamberSite C a=chamberSite C b := by
  have h : liftOrigin C a=liftOrigin C b := by
    unfold liftOrigin; rw [native_vertex_sites C ha hb]; abel
  funext s; unfold chamberSite; rw [h]

private theorem displacement_norm (p q : Point) : lor (delta p q) (delta p q)=2-2*pairing p q := by
  let d := delta p q
  have e (x y : Point) : lor (unitLift x) (unitLift y)=pairing x y := lift_pair x y
  change lor d (unitLift q-unitLift p)=_
  rw [map_sub,lor_comm d,lor_comm d]; dsimp only [d,delta]
  rw [map_sub,map_sub,e,e,e,e,pair_self,pair_self,pair_sym q p]; ring

omit [Finite I] in
theorem normal_norm (w : Walls C) : lor (normal C w) (normal C w)=2-2*C.edgeCosh ∧ 1<C.edgeCosh := by
  let p := w.property.choose
  let q := w.property.choose_spec.choose
  have base : Edge C p q := w.property.choose_spec.choose_spec.1
  obtain ⟨i,named⟩ := base
  have v := C.length i p q named
  obtain ⟨f,P,k,_,h0,h1⟩ := named
  change lor (delta p q) (delta p q)=_ ∧ _
  rw [displacement_norm,v]
  exact ⟨rfl,v ▸ h0 ▸ h1 ▸ edge_strict P k⟩

private theorem site_diff (a : Point) {s t : Walls C → Bool} (w : Walls C) (changeSide : s w≠t w)
    (other : ∀ i, i≠w → s i=t i) :
    aligned (chamberSite C a t-chamberSite C a s) (normal C w) := by
  classical
  let coeff (b : Bool) : ℝ := if b then 1 else -1
  have expr : chamberSite C a t-chamberSite C a s=(coeff (t w)-coeff (s w)) • halfNormal C w := by
    unfold chamberSite SquareHex.Zone.site
    rw [add_sub_add_left_eq_sub,←Finset.sum_sub_distrib,Finset.sum_eq_single w,sub_smul]
    · intro i _ ne; rw [other i ne,sub_self]
    · simp
  rw [expr]
  cases e : s w <;> cases v : t w <;> simp [aligned,coeff,halfNormal,smul_smul,e,v] at changeSide ⊢ <;> norm_num

def wallReflection (w : Walls C) (z : R4) : R4 :=
  z - (2*lor (normal C w) z / lor (normal C w) (normal C w)) • normal C w

/-- For any feasible pair differing on exactly one wall, the actual
sites have the native edge cosine and the wall reflection takes one
future-unit lift to the other. -/
theorem reflected_neighbors {a : Point} (base : Vertex C a) {s t : Walls C → Bool}
    (hs : (chamber C s).Nonempty) (ht : (chamber C t).Nonempty) {w : Walls C}
    (flip : s w≠t w) (other : ∀ i, i≠w → s i=t i) :
    ∃ p q : Point, chamberSite C a s=unitLift p ∧ chamberSite C a t=unitLift q ∧
      pairing p q=C.edgeCosh ∧ wallReflection C w (unitLift p)=unitLift q ∧
      ∀ x : Point, (x∈bisector p q ↔ probe C w x=0) := by
  obtain ⟨p,ps⟩ := native_future_unit C base hs
  obtain ⟨q,qs⟩ := native_future_unit C base ht
  have diff := site_diff C a w flip other
  rw [ps,qs] at diff
  change aligned (delta p q) (normal C w) at diff
  have nn := normal_norm C w
  have dval (x : Point) : lor (delta p q) (unitLift x)=pairing x q-pairing x p := wall_value p q x
  have wall (x) : x∈bisector p q ↔ probe C w x=0 := by
    change pairing x p=pairing x q ↔ lor (normal C w) (unitLift x)=0
    have v := dval x
    rcases diff with h|h
    · rw [h] at v; constructor <;> intro e <;> linarith
    · rw [h,lor_comm,map_neg,lor_comm (unitLift x)] at v; constructor <;> intro e <;> linarith
  have norm := displacement_norm p q
  have d := dval p
  rw [pair_self] at d
  have hval : pairing p q=C.edgeCosh := by
    rcases diff with h|h
    · rw [h,nn.1] at norm; linarith
    · rw [h,map_neg,lor_comm (-normal C w),map_neg,neg_neg,nn.1] at norm; linarith
  refine ⟨p,q,ps,qs,hval,?_,wall⟩
  unfold wallReflection
  rw [nn.1]
  have den : 2-2*C.edgeCosh≠0 := by linarith only [nn.2]
  rcases diff with h|h
  · rw [h,hval] at d
    rw [show 2*lor (normal C w) (unitLift p)/(2-2*C.edgeCosh) = -1 by apply (div_eq_iff den).mpr; linarith only [d]]
    rw [←h]; dsimp [delta]; module
  · rw [h,lor_comm,map_neg,lor_comm (unitLift p),hval] at d
    rw [show 2*lor (normal C w) (unitLift p)/(2-2*C.edgeCosh) = 1 by apply (div_eq_iff den).mpr; linarith only [d]]
    have val : normal C w = -delta p q := by rw [h,neg_neg]
    rw [val]; dsimp [delta]; module

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.anchor_independent
#print axioms SquareHex.NativeSites.reflected_neighbors
