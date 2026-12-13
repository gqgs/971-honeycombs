import NativeLiftSupport

/-! Boundary chambers and facet poles, directly from the measured native faces. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

def lor (d : R4) := evalRow (fun j => (weight j : ℝ)*d j)
theorem lor_comm (d z : R4) : lor d z = lor z d := by
  change Projective.form d z = Projective.form z d
  unfold Projective.form
  apply Finset.sum_congr rfl
  intro i _; ring

/-- In the native face a chord parallel to the chosen side joins each
vertex to its reflection. All coordinates are physical future-unit lifts. -/
theorem mirror_chord {f} (P : CyclicPolygon f) (k : even f) {v : Point} (hv : v∈P.vertices) :
    ∃ y ∈ P.vertices, ∃ b : ℝ, b≠0 ∧
      unitLift y = unitLift v + b • delta (P.vertex 0) (P.vertex 1) := by
  obtain ⟨i,rfl⟩ := hv
  rcases k with rfl|rfl
  · fin_cases i
    case' «0» => refine ⟨P.point ⟨1,by decide⟩,⟨_,rfl⟩,1,by norm_num,?_⟩
    case' «1» => refine ⟨P.point ⟨0,by decide⟩,⟨_,rfl⟩,(-1),by norm_num,?_⟩
    case' «2» => refine ⟨P.point ⟨3,by decide⟩,⟨_,rfl⟩,(-1),by norm_num,?_⟩
    case' «3» => refine ⟨P.point ⟨2,by decide⟩,⟨_,rfl⟩,1,by norm_num,?_⟩
    all_goals
      funext j
      have h0 := congrFun (P.next_lift 0) j
      have h1 := congrFun (P.next_lift 1) j
      have h2 := congrFun (P.next_lift 2) j
      norm_num [integerStep,CyclicPolygon.point,delta,Pi.smul_apply] at h0 h1 h2 ⊢
      <;> linarith
  · fin_cases i
    case' «0» => refine ⟨P.point ⟨1,by decide⟩,⟨_,rfl⟩,1,by norm_num,?_⟩
    case' «1» => refine ⟨P.point ⟨0,by decide⟩,⟨_,rfl⟩,(-1),by norm_num,?_⟩
    case' «2» => refine ⟨P.point ⟨5,by decide⟩,⟨_,rfl⟩,(-2),by norm_num,?_⟩
    case' «3» => refine ⟨P.point ⟨4,by decide⟩,⟨_,rfl⟩,(-1),by norm_num,?_⟩
    case' «4» => refine ⟨P.point ⟨3,by decide⟩,⟨_,rfl⟩,1,by norm_num,?_⟩
    case' «5» => refine ⟨P.point ⟨2,by decide⟩,⟨_,rfl⟩,2,by norm_num,?_⟩
    all_goals
      funext j
      have h0 := congrFun (P.next_lift 0) j
      have h1 := congrFun (P.next_lift 1) j
      have h2 := congrFun (P.next_lift 2) j
      norm_num [integerStep,CyclicPolygon.point,delta,Pi.smul_apply] at h0 h1 h2 ⊢
      <;> linarith

/-- A nearest vertex in a regular face lies weakly on the observer's
side of each facet-edge bisector. No nearest-site table is supplied. -/
theorem nearest_side {f} (P : CyclicPolygon f) (k : even f) (x v : Point) (hv : v∈P.vertices)
    (nearest : ∀ y ∈ P.vertices, pairing x v ≤ pairing x y) :
    0 ≤ lor (delta (P.vertex 0) (P.vertex 1)) (unitLift x) *
      lor (delta (P.vertex 0) (P.vertex 1)) (unitLift v) := by
  let d := delta (P.vertex 0) (P.vertex 1)
  obtain ⟨y,hy,b,hb,h⟩ := mirror_chord P k hv
  have pair (a z : Point) : lor (unitLift a) (unitLift z)=pairing a z := lift_pair a z
  have norm (a : Point) : lor (unitLift a) (unitLift a)=1 := (pair a a).trans (pair_self a)
  have n := norm y
  change unitLift y=unitLift v+b • d at h
  have sc (a : R4) : lor a (unitLift y)=lor a (unitLift v)+b*lor a d := by
    rw [h,map_add,map_smul,smul_eq_mul]
  rw [sc,lor_comm (unitLift y),sc,lor_comm (unitLift y),sc,lor_comm (unitLift v) d,norm] at n
  have dd : lor d d < 0 := by
    have cp : lor d (unitLift (P.vertex 0))=pairing (P.vertex 0) (P.vertex 1)-1 := by
      rw [lor_comm]; dsimp [d,delta]; rw [map_sub,pair,norm]
    have cq : lor d (unitLift (P.vertex 1))=1-pairing (P.vertex 0) (P.vertex 1) := by
      rw [lor_comm]; dsimp [d,delta]; rw [map_sub,norm,pair,pair_sym]
    change lor d (unitLift _ - unitLift _) < 0
    rw [map_sub,cq,cp]; linarith only [edge_strict P k]
  have ort : b*(2*lor d (unitLift v)+b*lor d d)=0 := by linarith only [n]
  have offset := (mul_eq_zero.mp ort).resolve_left hb
  have cmp := nearest y hy
  rw [←pair,←pair,sc,lor_comm (unitLift x) d] at cmp
  change 0 ≤ lor d (unitLift x)*lor d (unitLift v)
  nlinarith only [mul_nonneg (show 0 ≤ b*lor d (unitLift x) by linarith only [cmp]) (neg_nonneg.mpr dd.le),
    congrArg (fun t : ℝ => t * lor d (unitLift x)) offset]

variable {I : Type*} [Finite I] (C : CellData I)

/-- All native walls passing through the same facet point annihilate
the Lorentz dual of its supporting row. This is the common facet pole
used to continue an interior intersection line to the boundary. -/
theorem common_facet_pole (w : Walls C) {i : I} {p : Point} (hp : p∈facets C.rows i)
    (onWall : probe C w p=0) : evalRow (C.rows i) (normal C w)=0 := by
  obtain ⟨f,P,_,face,align⟩ := measured_facet_wall C w hp onWall
  have van (j : ℤ) : evalRow (C.rows i) (unitLift (P.vertex j))=0 := by
    have mem : P.vertex j ∈ facets C.rows i := face ▸ P.vertex_in_body j
    have e := mem.2
    rw [row_at,mul_eq_zero] at e
    exact e.resolve_right (radius_pos _).ne'
  have h : evalRow (C.rows i) (delta (P.vertex 0) (P.vertex 1))=0 := by
    rw [delta,map_sub,van,van,sub_self]
  rcases align with a|a
  · rwa [a] at h
  · rw [a,map_neg,neg_eq_zero] at h; exact h

theorem facet_nearest_sign (w : Walls C) {i : I} {f} (Q : CyclicPolygon f)
    (face : Q.body=facets C.rows i) {x v : Point} (hx : x∈Q.body) (hv : v∈Q.vertices)
    (nearest : ∀ y ∈ Q.vertices, pairing x v ≤ pairing x y) :
    0 ≤ probe C w x * probe C w v := by
  by_contra! opp
  have vx := hull_contains Q.vertices hv
  obtain ⟨p,hp,onWall⟩ := face_hit C (face ▸ hx) (face ▸ vx) opp
  obtain ⟨g,P,k,pf,al⟩ := measured_facet_wall C w hp (by
    change pairing p _ = pairing p _ at onWall
    change value (row _ _) p=0
    rw [wall_value,onWall,sub_self])
  have same : Q.vertices=P.vertices := by
    ext y
    rw [←Q.peaks,←P.peaks,face,pf]
  have sign := nearest_side P k x v (same ▸ hv) (same ▸ nearest)
  change lor (normal C w) (unitLift x) * lor (normal C w) (unitLift v) < 0 at opp
  rcases al with a|a
  · rw [a] at sign; linarith
  · rw [a,lor_comm _ (unitLift x),lor_comm _ (unitLift v),map_neg,map_neg,neg_mul_neg,
      lor_comm (unitLift x),lor_comm (unitLift v)] at sign
    linarith

/-- Every strict sign chamber meeting a native facet has a true native
vertex as its site, even if the point of contact is not a named vertex. -/
theorem facet_chamber_site {anchor : Point} (a : Vertex C anchor) {i : I} {x : Point}
    (hx : x∈facets C.rows i) {s : Walls C → Bool} (hs : flat x∈chamber C s) :
    ∃ v : Point, Vertex C v ∧ v∈facets C.rows i ∧ signAt C v=s ∧ chamberSite C anchor s=unitLift v := by
  classical
  obtain ⟨f,P,k,face⟩ := C.regular i
  let z : Fin (order f) := ⟨0,by rcases k with rfl|rfl <;> decide⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun j => pairing x (P.point j)) ⟨z,Finset.mem_univ _⟩
  let v := P.point j
  have hv : v∈P.vertices := ⟨j,rfl⟩
  have vp : Vertex C v := ⟨i,f,P,face,hv⟩
  have eq : signAt C v=s := by
    funext w
    have h := facet_nearest_sign C w P face (face.symm ▸ hx) hv (by rintro y ⟨l,rfl⟩; exact hj l (Finset.mem_univ _))
    have sv := (actual_chamber C vp).2 w
    have sx := hs.2 w
    change 0 < SquareHex.Zone.oriented (signAt C v w) (wallForm C w) (flat v) at sv
    change 0 < SquareHex.Zone.oriented (s w) (wallForm C w) (flat x) at sx
    cases e : signAt C v w <;> cases g : s w <;>
      simp [SquareHex.Zone.oriented,e,g,wall_measure,mul_pos_iff_of_pos_right (radius_pos _)] at sv sx ⊢
    · exact (mul_neg_of_neg_of_pos (neg_of_mul_neg_left sx (radius_pos _).le) sv).not_ge h
    · exact (mul_neg_of_pos_of_neg sx (neg_of_mul_neg_left sv (radius_pos _).le)).not_ge h
  exact ⟨v,vp,face ▸ hull_contains _ hv,eq,eq ▸ actual_site C a vp⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.mirror_chord
#print axioms SquareHex.NativeSites.facet_chamber_site
#print axioms SquareHex.NativeSites.common_facet_pole
