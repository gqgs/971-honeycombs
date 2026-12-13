import NativeCellBelts

/-! The incidence rule for the native belt follows from the physical
facets and their common side length. -/
namespace SquareHex.NativeBelt
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein SquareHex.NativeWall SquareHex.Section
noncomputable section
variable {I : Type*}

theorem hull_inhabited {S : Set Point} {x : Point} (hx : x ∈ hull S) : S.Nonempty := by
  by_contra! h
  rw [h] at hx
  have bad := hx (four 0 0 0 1) (fun _ hy => hy.elim)
  rw [affineLinear] at bad
  norm_num [four,V.dot,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide] at bad

private theorem peak_generator {S A : Set Point} {x : Point} (finite : S.Finite)
    (sub : S ⊆ A) (mem : x ∈ hull S) (exposed : Peak A x) : x ∈ S := by
  obtain ⟨_,n,strict⟩ := exposed
  let l := four n.x n.y n.z (-n.dot x.val)
  have ev (p : Point) : linear l (hom p.val) = n.dot p.val - n.dot x.val := by
    simp [l,affineLinear,four,V.dot]; ring
  have sup (p : Point) (hp : p ∈ S) : linear l (hom p.val) ≤ 0 := by
    rw [ev]; by_cases e : p=x
    · simp [e]
    · exact sub_nonpos.mpr (strict p (sub hp) e).le
  have face := Census.SiteSolids.exposed_vertices S finite l sup mem (by rw [ev,sub_self])
  obtain ⟨p,hp,eq⟩ := hull_inhabited face
  by_cases e : p=x
  · exact e ▸ hp
  · rw [ev] at eq; have := strict p (sub hp) e; linarith

theorem vertex_transfer {h : I → R4} {i j : I} {f g} (P : CyclicPolygon f) (Q : CyclicPolygon g)
    (pi : P.body=facets h i) (qj : Q.body=facets h j) {p : Point}
    (peak : Peak P.body p) (onQ : p ∈ Q.body) : p ∈ Q.vertices := by
  have source (v : Point) (hv : v ∈ Q.vertices) : v ∈ facets h j := qj ▸ hull_contains _ hv
  have val (v : Point) : linear (h i) (hom v.val)=affineRow (h i) (flat v) :=
    (value_scale _ _).symm.trans (row_at _ _).symm
  have support (v : Point) (hv : v ∈ Q.vertices) : linear (h i) (hom v.val)≤0 := by
    rw [val]; exact (source _ hv).1 i
  have hp : p ∈ facets h i := pi ▸ peak.1
  have clip := Census.SiteSolids.exposed_vertices Q.vertices (Set.finite_range _) (h i)
    support onQ ((val _).trans hp.2)
  have contained (v : Point) (hv : v ∈ Q.vertices ∧ linear (h i) (hom v.val)=0) : v ∈ P.body :=
    pi.symm ▸ (show v ∈ facets h i from ⟨(source _ hv.1).1,(val _).symm.trans hv.2⟩)
  exact (peak_generator ((Set.finite_range Q.point).subset (fun _ h => h.1)) contained clip peak).1

def reversePoly {f} (P : CyclicPolygon f) : CyclicPolygon f where
  center:=P.center
  vertex i:=P.vertex (-i)
  period i:=by
    have per := P.period (-(i+(match f with | .tri=>3 | .quad=>4 | .hex=>6)))
    cases f <;> exact per.symm.trans (congrArg P.vertex (by dsimp; omega))
  radial:=P.radial
  nontrivial:=P.nontrivial
  circum _:=P.circum _
  centralGram i j:=by
    rw [P.centralGram,show -j- -i= -(j-i) by abel,Int.cast_neg,mul_neg,neg_div,Real.cos_neg]

theorem reverse_body {f} (P : CyclicPolygon f) : (reversePoly P).body=P.body := by
  ext p; constructor
  · intro h l test; apply h l; rintro _ ⟨i,rfl⟩; exact P.vertex_in_body (-i.val:ℤ) l test
  · intro h l test; apply h l; rintro _ ⟨i,rfl⟩
    simpa [reversePoly,CyclicPolygon.point] using (reversePoly P).vertex_in_body (-i.val:ℤ) l test

theorem adjacent_chord {f} (P : CyclicPolygon f) (k : even f) (j : Fin (order f))
    (same : pairing (P.vertex 0) (P.point j)=pairing (P.vertex 0) (P.vertex 1)) :
    P.point j = P.vertex 1 ∨ P.point j = P.vertex (-1) := by
  let n : ℤ := order f
  have ns : (n:ℝ)=sides f := by rcases k with rfl|rfl <;> rfl
  rw [CyclicPolygon.point,P.chord,P.chord] at same
  have rpos : 0<P.radial^2-1 := by nlinarith [P.nontrivial]
  have exactCos : Real.cos (2*Real.pi * (1:ℝ) / n) = Real.cos (2*Real.pi * (j.val:ℝ)/n) := by
    simp only [Int.sub_zero,Int.cast_one,Int.cast_natCast,←ns] at same
    apply (mul_left_cancel₀ rpos.ne')
    linarith only [same]
  obtain ⟨m,h|h⟩ := Real.cos_eq_cos_iff.mp exactCos
  all_goals
    have nz : (n:ℝ)≠0 := by rcases k with rfl|rfl <;> norm_num [n,order]
    field_simp [nz] at h
  · have e : (j.val:ℝ) = (m:ℝ)*(n:ℝ)+1 := by
      linarith only [h]
    have ei : (j.val:ℤ) = m*n+1 := by exact_mod_cast e
    left; apply congrArg P.vertex
    rcases k with rfl|rfl <;> simp [n,order] at ei <;> have := j.isLt <;> simp [order] at * <;> omega
  · have e : (j.val:ℝ) = (m:ℝ)*(n:ℝ)-1 := by
      linarith only [h]
    have ei : (j.val:ℤ) = m*n-1 := by exact_mod_cast e
    right
    rcases k with rfl|rfl
    · have ej := j.isLt; simp [n,order] at ei ej
      have z : (j.val:ℤ)= -1+4 := by omega
      exact (congrArg P.vertex z).trans (P.period (-1))
    · have ej := j.isLt; simp [n,order] at ei ej
      have z : (j.val:ℤ)= -1+6 := by omega
      exact (congrArg P.vertex z).trans (P.period (-1))

/-- Uniform measured facet lengths imply the combinatorial common-side
property for an otherwise arbitrary native supporting-halfspace surface. -/
theorem shared_of_regular {h : I → R4} (regular : ∀ i, ∃ f, ∃ P : CyclicPolygon f, even f ∧ P.body=facets h i)
    {q : ℝ} (length : ∀ i a b, Named (facets h) i a b → pairing a b=q) : SharedSides (facets h) := by
  intro i j a b named aj bj
  have eq := length _ _ _ named
  obtain ⟨f,P,kp,pi,rfl,rfl⟩ := named
  obtain ⟨g,Q,kg,qj⟩ := regular j
  have low : 1 < order f := by rcases kp with rfl|rfl <;> decide
  have pk0 : Peak P.body (P.vertex 0) := P.peak_point ⟨0,by omega⟩
  have pk1 : Peak P.body (P.vertex 1) := P.peak_point ⟨1,low⟩
  obtain ⟨n,vn⟩ := vertex_transfer P Q pi qj pk0 (qj.symm ▸ aj)
  have second := vertex_transfer P Q pi qj pk1 (qj.symm ▸ bj)
  let R := shifted Q (n.val:ℤ)
  have rb : R.body=facets h j := (shifted_body Q _).trans qj
  have root : R.vertex 0=P.vertex 0 := by simpa [R,shifted,CyclicPolygon.point] using vn
  have pk := Q.peaks.mpr second
  have vertex : P.vertex 1 ∈ R.vertices := R.peaks.mp ((shifted_body Q _).symm ▸ pk)
  obtain ⟨s,hs⟩ := vertex
  have d := length j _ _ ⟨g,R,kg,rb,rfl,rfl⟩
  have chord : pairing (R.vertex 0) (R.point s) = pairing (R.vertex 0) (R.vertex 1) := by rw [d,root,hs,eq]
  rcases adjacent_chord R kg s chord with fwd|rev
  · exact ⟨g,R,kg,rb,root,fwd.symm.trans hs⟩
  · exact ⟨g,reversePoly R,kg,(reverse_body R).trans rb,by simpa [reversePoly] using root,rev.symm.trans hs⟩

/-- Physical surface version of the complete belt theorem. It requires
the true supporting halfspaces, measured regular facets, and common edge
length. The shared-side condition is now a conclusion. -/
theorem regular_cut_facets [Finite I] (h : I → R4)
    (regular : ∀ i, ∃ f, ∃ P : CyclicPolygon f, even f ∧ P.body=facets h i)
    {q : ℝ} (length : ∀ i a b, Named (facets h) i a b → pairing a b=q)
    (compact : IsCompact (poly (fun i => affineRow (h i))))
    (inBall : poly (fun i => affineRow (h i)) ⊆ ball)
    {o : Triple} (inside : ∀ i, affineRow (h i) o < 0)
    {root j : I} {a b : Point} (edge : Named (facets h) root a b) :
    ((facets h j ∩ bisector a b).Nonempty) ↔ reached (facets h) a b j :=
  all_cut_facets h (shared_of_regular regular length) compact inBall inside edge

/-- No native facet vertex anywhere in the cell lies on a recovered
wall, including vertices of facets remote from the initial edge. -/
theorem no_native_vertex [Finite I] (h : I → R4)
    (regular : ∀ i, ∃ f, ∃ P : CyclicPolygon f, even f ∧ P.body=facets h i)
    {q : ℝ} (length : ∀ i a b, Named (facets h) i a b → pairing a b=q)
    (compact : IsCompact (poly (fun i => affineRow (h i))))
    (inBall : poly (fun i => affineRow (h i)) ⊆ ball)
    {o : Triple} (inside : ∀ i, affineRow (h i) o < 0)
    {root j : I} {a b : Point} (edge : Named (facets h) root a b) {f}
    (Q : CyclicPolygon f) (qj : Q.body=facets h j) {p : Point} (vertex : p∈Q.vertices) :
    p ∉ bisector a b := by
  intro hit
  have qpeak := Q.peaks.mpr vertex
  obtain ⟨u,v,reach,g,P,k,pj,p0,p1⟩ :=
    (regular_cut_facets h regular length compact inBall inside edge).mp ⟨p,qj ▸ qpeak.1,hit⟩
  have pp : p∈P.vertices := P.peaks.mp ((pj.trans qj.symm).symm ▸ qpeak)
  apply vertices_avoid P k pp
  rwa [p0,p1,reach.wall]


end
end SquareHex.NativeBelt
#print axioms SquareHex.NativeBelt.shared_of_regular
#print axioms SquareHex.NativeBelt.regular_cut_facets
#print axioms SquareHex.NativeBelt.no_native_vertex
