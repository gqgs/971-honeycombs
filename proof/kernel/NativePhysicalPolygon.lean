import NativeCanonicalCells

/-! Read the circumcenter and the measured polygon from the chord distances
of an unordered physical face equipped only with a cyclic numbering. For an
even regular polygon the midpoint of opposite vertices is its center. -/
namespace SquareHex.NativeSites.Physical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation Real
open FreeInventory.Klein FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall
noncomputable section

def angular (f : FaceLabel) (i j : ℤ) : ℝ := 2*π*((j-i:ℤ):ℝ)/sides f
def radialSq (f : FaceLabel) (q : ℝ) := if f=.quad then q else 2*q-1

/-- Circumcenter-free regular-face data. Only the facet set, the cyclic
ordering of its sites and their mutual hyperbolic distances occur. -/
def ChordFace (f : FaceLabel) (q : ℝ) (A : Set Point) :=
  ∃ v : ℤ→Point, (∀ i,v (i+(order f:ℤ))=v i) ∧
    hull (range (fun j : Fin (order f)=>v j.val))=A ∧
    ∀ i j,pairing (v i) (v j)=radialSq f q-(radialSq f q-1)*cos (angular f i j)

private theorem diam_angle {f} (kind : even f) : angular f 0 (halfOrder f)=π := by
  rcases kind with rfl|rfl <;> norm_num [angular,halfOrder,sides] <;> ring

private theorem opposite_angle {f} (kind : even f) (i : ℤ) :
    angular f (halfOrder f) i=angular f 0 i-π := by
  rcases kind with rfl|rfl <;> norm_num [angular,halfOrder,sides] <;> ring

private theorem first_chord {f} (kind : even f) (q : ℝ) :
    radialSq f q-(radialSq f q-1)*cos (angular f 0 1)=q := by
  rcases kind with rfl|rfl
  · rw [show angular .quad 0 1=π/2 by norm_num [angular,sides]; ring,Real.cos_pi_div_two]
    simp [radialSq]
  · rw [show angular .hex 0 1=π/3 by norm_num [angular,sides]; ring,Real.cos_pi_div_three]
    simp [radialSq]; ring

theorem polygon_from_chords {f : FaceLabel} (kind : even f) {q : ℝ} (hq : 1<q) {A : Set Point}
    (data : ChordFace f q A) :
    ∃ P : CyclicPolygon f,P.body=A ∧ pairing (P.vertex 0) (P.vertex 1)=q := by
  obtain ⟨v,per,body,ch⟩ := data
  let h := radialSq f q
  have high : 1<h := by rcases kind with rfl|rfl <;> simp [h,radialSq] <;> linarith
  have hp : 0<h := by linarith
  let r := √h
  have rs : r^2=h := Real.sq_sqrt hp.le
  have rp : 0<r := Real.sqrt_pos.mpr hp
  have big : 1<r := by nlinarith only [rs,high,rp]
  let c := midpoint (v 0) (v (halfOrder f))
  have diam : pairing (v 0) (v (halfOrder f))=2*h-1 := by
    rw [ch,diam_angle kind,Real.cos_pi]; change h-(h-1)*(-1)=_; ring
  have root : √(2+2*pairing (v 0) (v (halfOrder f)))=2*r := by
    rw [diam,show 2+2*(2*h-1)=(2*r)^2 by nlinarith only [rs],Real.sqrt_sq (by positivity)]
  have circum (i : ℤ) : pairing c (v i)=r := by
    rw [show c=midpoint _ _ from rfl,midpoint_pair,root,ch,ch,opposite_angle kind,Real.cos_sub_pi]
    apply (div_eq_iff (by positivity : 2*r≠0)).mpr
    change h-(h-1)*_+(h-(h-1)*_)=_; nlinarith only [rs]
  let P : CyclicPolygon f := {
    center := c, vertex := v, period := fun i=>by cases f <;> exact per i
    radial := r, nontrivial := big, circum := circum
    centralGram := fun i j=>by
      rw [metric_cosine,circum,circum,ch]
      change triangleCosine r r (h-(h-1)*cos (angular f i j))=_
      rw [triangleCosine,←sq (r^2-1),Real.sqrt_sq (by linarith only [rs,high])]
      apply (div_eq_iff (by linarith only [rs,high] : r^2-1≠0)).mpr
      change _=cos (angular f i j)*(r^2-1)
      rw [←rs]; ring }
  exact ⟨P,body,(ch 0 1).trans (first_chord kind q)⟩

theorem chord_face_iff {f : FaceLabel} (kind : even f) {q : ℝ} (hq : 1<q) {A : Set Point} :
    ChordFace f q A ↔ ∃ P : CyclicPolygon f,P.body=A ∧ pairing (P.vertex 0) (P.vertex 1)=q := by
  refine ⟨polygon_from_chords kind hq,?_⟩
  rintro ⟨P,body,side⟩
  have first := P.chord 0 1
  rw [side] at first
  have rs : P.radial^2=radialSq f q := by
    rcases kind with rfl|rfl
    · change q=_-_*cos (angular .quad 0 1) at first
      rw [show angular .quad 0 1=π/2 by norm_num [angular,sides]; ring,Real.cos_pi_div_two] at first
      simpa [radialSq] using first.symm
    · change q=_-_*cos (angular .hex 0 1) at first
      rw [show angular .hex 0 1=π/3 by norm_num [angular,sides]; ring,Real.cos_pi_div_three] at first
      simp [radialSq]; linarith only [first]
  exact ⟨P.vertex,(fun i=>by cases f <;> exact P.period i),body,fun i j=>by rw [P.chord,rs]; rfl⟩

/-- The distance between consecutive vertices is intrinsic to the physical
point set: it is the least pairing of two distinct exposed vertices. -/
private theorem shortest {f} (P : CyclicPolygon f) (kind : even f) {x y : Point}
    (hx : Peak P.body x) (hy : Peak P.body y) (ne : x≠y) :
    pairing (P.vertex 0) (P.vertex 1)≤pairing x y := by
  obtain ⟨i,rfl⟩ := P.peaks.mp hx
  let R := shifted P (i.val:ℤ)
  have first : R.vertex 0=P.point i := by simp [R,shifted,CyclicPolygon.point]
  have yp : Peak R.body y := (shifted_body P (i.val:ℤ)).symm ▸ hy
  obtain ⟨j,rfl⟩ := R.peaks.mp yp
  have side : pairing (P.vertex 0) (P.vertex 1)=pairing (R.vertex 0) (R.vertex 1) := by
    rw [P.chord,R.chord]; congr 1
  rw [side,←first]
  let F := fun z : ℤ=>pairing (R.vertex 0) (R.vertex z)
  have recu (z : ℤ) : F (z+3)=(integerStep f:ℝ)*F (z+2)-(integerStep f:ℝ)*F (z+1)+F z := by
    simpa only [map_add,map_sub,map_smul,smul_eq_mul,show ∀ x y,lor (unitLift x) (unitLift y)=pairing x y from lift_pair,F]
      using congrArg (lor (unitLift (R.vertex 0))) (R.next_lift z)
  have zero : F 0=1 := pair_self _
  have back : F (-1)=F 1 := by
    change pairing _ _=pairing _ _; rw [R.chord,R.chord]
    rw [show 2*π*(((-1:ℤ)-0:ℤ):ℝ)/sides f= -(2*π*(((1:ℤ)-0:ℤ):ℝ)/sides f) by norm_num; ring,cos_neg]
  have pos : 1<F 1 := edge_strict R kind
  have s := recu (-1); have t := recu 0; have u := recu 1; have w := recu 2
  have neq : R.vertex 0≠R.point j := first.symm ▸ ne
  change F 1≤F j.val
  rcases kind with rfl|rfl
  · norm_num [integerStep] at s t
    fin_cases j <;> first | exact (neq rfl).elim | (norm_num <;> linarith only [s,t,zero,back,pos])
  · norm_num [integerStep] at s t u w
    fin_cases j <;> first | exact (neq rfl).elim | (norm_num <;> linarith only [s,t,u,w,zero,back,pos])

theorem side_of_same_body {f g} (P : CyclicPolygon f) (Q : CyclicPolygon g) (p : even f) (q : even g)
    (same : P.body=Q.body) : pairing (P.vertex 0) (P.vertex 1)=pairing (Q.vertex 0) (Q.vertex 1) := by
  have bound {f g} (U : CyclicPolygon f) (V : CyclicPolygon g) (hu : even f) (hv : even g) (eq : U.body=V.body) :
      pairing (U.vertex 0) (U.vertex 1)≤pairing (V.vertex 0) (V.vertex 1) := by
    have n : 1<order g := by rcases hv with rfl|rfl <;> decide
    apply shortest U hu _ _ (endpoints_distinct V hv)
    · rw [eq]; exact V.peak_point ⟨0,by omega⟩
    · rw [eq]; exact V.peak_point ⟨1,n⟩
  exact le_antisymm (bound P Q p q same) (bound Q P q p same.symm)

end
end SquareHex.NativeSites.Physical
#print axioms SquareHex.NativeSites.Physical.polygon_from_chords
#print axioms SquareHex.NativeSites.Physical.side_of_same_body
#print axioms SquareHex.NativeSites.Physical.chord_face_iff
