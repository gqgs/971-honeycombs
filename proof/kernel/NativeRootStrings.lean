import NativeFacetDirections

/-! The active displacement vectors of the measured native arrangement
are closed under reflections, with integral simply-laced Cartan coefficients. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

theorem lor_add_left (x y z : R4) : lor (x+y) z=lor x z+lor y z := by
  rw [lor_comm (x+y),map_add,lor_comm z x,lor_comm z y]
theorem lor_sub_left (x y z : R4) : lor (x-y) z=lor x z-lor y z := by
  rw [lor_comm (x-y),map_sub,lor_comm z x,lor_comm z y]
theorem lor_neg_left (x y : R4) : lor (-x) y= -lor x y := by
  rw [lor_comm (-x),map_neg,lor_comm y x]
theorem lor_smul_left (c : ℝ) (x y : R4) : lor (c • x) y=c*lor x y := by
  rw [lor_comm (c • x),map_smul,smul_eq_mul,lor_comm y x]

theorem square_orthogonal (P : CyclicPolygon .quad) : lor (sideVec P 0) (sideVec P 1)=0 := by
  let X := unitLift (P.vertex 0)
  let A := sideVec P 0
  let B := sideVec P 1
  have h1 : unitLift (P.vertex 1)=X+A := by dsimp [X,A,sideVec,delta]; abel
  have h2 : unitLift (P.vertex 2)=X+A+B := by dsimp [X,A,B,sideVec,delta]; abel
  have h3 : unitLift (P.vertex 3)=X+B := by
    have h := P.next_lift 0
    norm_num [integerStep] at h
    rw [h,h1,h2]; abel
  have unit (i : ℤ) : lor (unitLift (P.vertex i)) (unitLift (P.vertex i))=1 :=
    (lift_pair _ _).trans (pair_self _)
  have z := unit 0; change lor X X=1 at z
  have a := unit 1; have b := unit 3; have c := unit 2
  rw [h1] at a; rw [h2] at c; rw [h3] at b
  simp only [lor_add_left,map_add] at a b c
  change lor A B=0
  linarith only [a,b,c,z,lor_comm B A]

variable {I : Type*} [Finite I] (C : CellData I)
def directions := {d : R4 | ∃ w : Walls C, aligned d (normal C w)}
def rootsAt (p : Point) := {d : R4 | d∈directions C ∧ lor d (unitLift p)=0}

omit [Finite I] in
theorem edge_direction {a b : Point} (e : Edge C a b) : delta a b∈directions C := by
  let w := wallOf C e
  have wk : key (w.property.choose) (w.property.choose_spec.choose)=w.val :=
    w.property.choose_spec.choose_spec.2
  have mem : normal C w∈w.val := by
    rw [←wk]; exact Set.mem_insert _ _
  exact ⟨w,aligned_symm (show aligned (normal C w) (delta a b) from mem)⟩

omit [Finite I] in
theorem side_direction {i : I} {f} (P : CyclicPolygon f) (kind : even f)
    (face : P.body=facets C.rows i) (j : ℤ) : sideVec P j∈directions C :=
  edge_direction C ⟨i,f,shifted P j,kind,(shifted_body P j).trans face,by simp [shifted],rfl⟩

omit [Finite I] in
theorem direction_norm {d : R4} (h : d∈directions C) : lor d d=2-2*C.edgeCosh := by
  obtain ⟨w,e|e⟩ := h
  · exact e ▸ (normal_norm C w).1
  · simpa [e,lor_neg_left] using (normal_norm C w).1

omit [Finite I] in
theorem hex_pairing {i : I} (P : CyclicPolygon .hex) (face : P.body=facets C.rows i) :
    2*lor (sideVec P 0) (sideVec P 1)=lor (sideVec P 0) (sideVec P 0) := by
  let A := sideVec P 0
  let B := sideVec P 1
  have norm (j : ℤ) := direction_norm C (side_direction C P (Or.inr rfl) face j)
  have diff := norm 2
  rw [hex_third] at diff
  change lor (B-A) (B-A)=_ at diff
  rw [lor_sub_left,map_sub,map_sub,lor_comm B A] at diff
  change 2*lor A B=lor A A
  linarith only [diff,norm 0,norm 1]

omit [Finite I] in
theorem direction_neg {x : R4} (h : x∈directions C) : -x∈directions C := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,aligned_comp (Or.inr rfl) hw⟩

private def StringWitness (a b : R4) := ∃ k : ℤ, -2≤k ∧ k≤2 ∧
    2*lor a b=(k:ℝ)*lor a a ∧ b-(k:ℝ) • a∈directions C

omit [Finite I] in
private theorem string_signs {a b x y : R4} (h : StringWitness C a b)
    (hx : aligned x a) (hy : aligned y b) : StringWitness C x y := by
  obtain ⟨k,lo,hi,e,r⟩ := h
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact ⟨k,lo,hi,e,r⟩
  · refine ⟨-k,by omega,by omega,?_,?_⟩
    · rw [map_neg,Int.cast_neg]; linarith only [e]
    · simpa [neg_sub,Int.cast_neg,neg_smul,sub_eq_add_neg,add_comm] using direction_neg C r
  · refine ⟨-k,by omega,by omega,?_,?_⟩
    · simp only [lor_neg_left,map_neg,neg_neg,Int.cast_neg]; linarith only [e]
    · simpa using r
  · refine ⟨k,lo,hi,by simpa only [lor_neg_left,map_neg,neg_neg] using e,?_⟩
    simpa [neg_sub,smul_neg,sub_eq_add_neg,add_comm] using direction_neg C r

private theorem from_facet {p : Point} {i : I} {u v : Walls C} (onFace : p∈facets C.rows i)
    (hu : probe C u p=0) (hv : probe C v p=0) :
    StringWitness C (normal C u) (normal C v) := by
  obtain ⟨f,P,kind,face,a⟩ := measured_facet_wall C u onFace hu
  obtain ⟨j,jv⟩ := facet_direction C v onFace hv P kind face
  let A := sideVec P 0
  let B := sideVec P 1
  have aw : aligned (normal C u) A := aligned_symm a
  have rd (n : ℤ) := side_direction C P kind face n
  rcases side_list P kind j with ha|hb|⟨rfl,hd⟩
  · apply string_signs C _ aw (aligned_comp jv ha)
    refine ⟨2,by decide,by decide,by norm_num [A],?_⟩
    simpa [A,two_smul,sub_add_eq_sub_sub] using direction_neg C (rd 0)
  · apply string_signs C _ aw (aligned_comp jv hb)
    rcases kind with rfl|rfl
    · refine ⟨0,by decide,by decide,?_,by simpa using rd 1⟩
      simp [A,square_orthogonal]
    · refine ⟨1,by decide,by decide,by simpa [A,B] using hex_pairing C P face,?_⟩
      simpa [A,B,hex_third] using rd 2
  · apply string_signs C _ aw (aligned_comp jv hd)
    refine ⟨-1,by decide,by decide,?_,?_⟩
    · rw [map_sub]; norm_num
      linarith only [hex_pairing C P face]
    · simpa [A,B] using rd 1

/-- The actual roots at a physical observer are closed under their
orthogonal reflections. The Cartan coefficient is integral and bounded.
The proof continues *each pair* to a common exterior polygon. -/
theorem native_root_string {p : Point} (inside : flat p∈nativeBody C)
    {a b : R4} (ha : a∈rootsAt C p) (hb : b∈rootsAt C p) :
    ∃ k : ℤ, -2≤k ∧ k≤2 ∧ 2*lor a b=(k:ℝ)*lor a a ∧ b-(k:ℝ) • a∈rootsAt C p := by
  obtain ⟨⟨u,au⟩,ap⟩ := ha
  obtain ⟨⟨v,bv⟩,bp⟩ := hb
  have hit {d : R4} {w : Walls C} (al : aligned d (normal C w)) (h : lor d (unitLift p)=0) :
      probe C w p=0 := by
    change lor (normal C w) (unitLift p)=0
    rcases al with eq|eq
    · rwa [eq] at h
    · simpa [eq,lor_neg_left] using h
  obtain ⟨i,z,face,uz,vz⟩ := common_wall_contact C inside u v (hit au ap) (hit bv bp)
  obtain ⟨k,lo,hi,eq,dir⟩ := string_signs C (from_facet C face uz vz) au bv
  exact ⟨k,lo,hi,eq,dir,by rw [lor_sub_left,lor_smul_left,ap,bp]; ring⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.square_orthogonal
#print axioms SquareHex.NativeSites.hex_pairing
#print axioms SquareHex.NativeSites.native_root_string
