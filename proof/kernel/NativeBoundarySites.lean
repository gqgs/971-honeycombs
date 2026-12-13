import NativeEdgeSites

/-! Native edge-graph connectivity and the unconditioned boundary
wall-site identity, derived from the actual finite convex polyhedron. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section
variable {I : Type*} [Finite I]

omit [Finite I] in
private theorem within_face (C : CellData I) {i f} (P : CyclicPolygon f) (k : even f)
    (face : P.body=facets C.rows i) {p z} (up : p∈P.vertices) (uz : z∈P.vertices) :
    Relation.ReflTransGen (Edge C) p z := by
  obtain ⟨j,hj⟩ := up
  let R := shifted P j.val
  have start : R.vertex 0=p := by simpa [R,shifted,CyclicPolygon.point] using hj
  have rv : z ∈ R.vertices := R.peaks.mp ((shifted_body P _).symm ▸ P.peaks.mpr uz)
  obtain ⟨t,ht⟩ := rv
  have path (n : ℕ) : Relation.ReflTransGen (Edge C) (R.vertex 0) (R.vertex n) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      apply ih.tail
      exact ⟨i,f,shifted R n,k,(shifted_body R _).trans ((shifted_body P _).trans face),
        by simp [shifted],by simp [shifted]⟩
  exact start ▸ ht ▸ path t.val

omit [Finite I] in
private theorem common_vertex (C : CellData I) {i j f g} (P : CyclicPolygon f) (Q : CyclicPolygon g)
    (pi : P.body=facets C.rows i) (qj : Q.body=facets C.rows j) {p : Point}
    (pf : p∈P.body) (qf : p∈Q.body) : ∃ y, y∈P.vertices ∧ y∈Q.vertices := by
  have val (v : Point) : linear (C.rows j) (hom v.val)=affineRow (C.rows j) (flat v) :=
    (value_scale _ _).symm.trans (row_at _ _).symm
  have source (v : Point) (hv : v ∈ P.vertices) : v ∈ facets C.rows i := pi ▸ hull_contains _ hv
  have hit := Census.SiteSolids.exposed_vertices P.vertices (Set.finite_range _) (C.rows j)
    (fun y hy => (val y).symm ▸ (source _ hy).1 j) pf ((val p).trans ((qj ▸ qf) : p∈facets C.rows j).2)
  obtain ⟨y,hy,eq⟩ := hull_inhabited hit
  have yin : y ∈ facets C.rows j := ⟨(source _ hy).1,(val _).symm.trans eq⟩
  exact ⟨y,hy,vertex_transfer P Q pi qj (P.peaks.mpr hy) (qj.symm ▸ yin)⟩

private theorem propagate {X : Type*} [TopologicalSpace X] (F : I → Set X) (G : I → Prop)
    (closed : ∀ i, IsClosed (F i)) (conn : IsPreconnected (⋃ i,F i))
    (step : ∀ i j, G i → (F i ∩ F j).Nonempty → G j)
    {i j} (start : G i) (fi : (F i).Nonempty) (fj : (F j).Nonempty) : G j := by
  classical
  by_contra endBad
  let u := ⋃ a : {j // G j}, F a.val
  let v := ⋃ a : {j // ¬G j}, F a.val
  have cover : (⋃ i,F i) ⊆ u ∪ v := by
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    by_cases g : G k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k,g⟩,hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,g⟩,hk⟩)
  obtain ⟨x,hx⟩ := fi
  obtain ⟨y,hy⟩ := fj
  obtain ⟨z,_,zu,zv⟩ := isPreconnected_closed_iff.mp conn u v
    (isClosed_iUnion_of_finite fun a => closed a.val) (isClosed_iUnion_of_finite fun a => closed a.val)
    cover ⟨x,mem_iUnion.mpr ⟨i,hx⟩,mem_iUnion.mpr ⟨⟨i,start⟩,hx⟩⟩
    ⟨y,mem_iUnion.mpr ⟨j,hy⟩,mem_iUnion.mpr ⟨⟨j,endBad⟩,hy⟩⟩
  obtain ⟨l,hl⟩ := mem_iUnion.mp zu
  obtain ⟨r,hr⟩ := mem_iUnion.mp zv
  exact r.property (step l.val r.val l.property ⟨z,hl,hr⟩)

/-- Connectivity of the native vertex graph from the physical halfspaces
and measured boundary. No paths, cycles, wall list or incidence graph
are part of the geometric input. -/
theorem native_paths (C : CellData I) {p z} (start : Vertex C p) (finish : Vertex C z) :
    Relation.ReflTransGen (Edge C) p z := by
  classical
  let a := fun j => affineRow (C.rows j)
  let F := fun j => {x : Triple | x∈poly a ∧ a j x=0}
  have closed (j : I) : IsClosed (F j) := by
    have eq : poly a = ⋂ j, {x | a j x ≤ 0} := by ext; simp [poly]
    exact (eq ▸ isClosed_iInter (fun j => isClosed_le (a j).continuous_of_finiteDimensional continuous_const)).inter
      (isClosed_eq (a j).continuous_of_finiteDimensional continuous_const)
  have union_eq : (⋃ j,F j)=boundary a := by ext x; simp [F,boundary,exists_and_left]
  have conn : IsPreconnected (⋃ j,F j) := by
    rw [union_eq]; apply boundary_preconnected a C.strict C.compact
    apply Module.one_lt_rank_of_one_lt_finrank
    simp [Module.finrank_prod]
  choose f Q k face using C.regular
  let G := fun j => ∀ t ∈ (Q j).vertices, Relation.ReflTransGen (Edge C) p t
  have next (i j : I) (good : G i) (hit : (F i ∩ F j).Nonempty) : G j := by
    obtain ⟨x,hi,hj⟩ := hit
    let y := kleinEquiv.symm ⟨x,C.inBall hi.1⟩
    have yi : y∈facets C.rows i := hi
    have yj : y∈facets C.rows j := hj
    obtain ⟨t,ti,tj⟩ := common_vertex C (Q i) (Q j) (face i) (face j) ((face i).symm ▸ yi) ((face j).symm ▸ yj)
    exact fun z hz => (good t ti).trans (within_face C _ (k j) (face j) tj hz)
  obtain ⟨i,g,P,pi,ip⟩ := start
  obtain ⟨j,b,T,tj,jz⟩ := finish
  have vp : p∈(Q i).vertices := (Q i).peaks.mp ((pi.trans (face i).symm) ▸ P.peaks.mpr ip)
  have vz : z∈(Q j).vertices := (Q j).peaks.mp ((tj.trans (face j).symm) ▸ T.peaks.mpr jz)
  have gi : G i := fun t ht => within_face C _ (k i) (face i) vp ht
  have in_i : p∈facets C.rows i := pi ▸ hull_contains _ ip
  have in_j : z∈facets C.rows j := tj ▸ hull_contains _ jz
  exact propagate F G closed conn next gi ⟨flat p,in_i⟩ ⟨flat z,in_j⟩ z vz

/-- All actual native vertices agree, simultaneously, with the wall-site
formula built only from the native edges and one actual vertex lift. -/
theorem native_vertex_sites (C : CellData I) {p z} (start : Vertex C p) (finish : Vertex C z) :
    unitLift z=unitLift p+(signedSum C z-signedSum C p) :=
  boundary_sites C (native_paths C start finish)

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.native_paths
#print axioms SquareHex.NativeSites.native_vertex_sites
