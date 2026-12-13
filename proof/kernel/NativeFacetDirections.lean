import NativePencilContact

/-! All signed edge directions on a measured square or hexagon in a
common four-dimensional Lorentz frame. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

def sideVec {f} (P : CyclicPolygon f) (j : ℤ) := delta (P.vertex j) (P.vertex (j+1))
theorem aligned_symm {a b : R4} (h : aligned a b) : aligned b a := by
  rcases h with e|e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e,neg_neg])
theorem aligned_comp {a b c : R4} (h : aligned a b) (g : aligned b c) : aligned a c := by
  rcases h with rfl|rfl <;> rcases g with rfl|e <;> simp_all [aligned]

theorem hex_third (P : CyclicPolygon .hex) :
    sideVec P 2=sideVec P 1-sideVec P 0 := by
  funext j
  have h := congrFun (P.next_lift 0) j
  norm_num [sideVec,delta,integerStep,Pi.smul_apply] at h ⊢
  linarith only [h]

/-- All directions on a single measured polygon, including either orientation.
The third hexagonal direction is the difference of its first two. -/
theorem side_list {f} (P : CyclicPolygon f) (kind : even f) (j : ℤ) :
    aligned (sideVec P j) (sideVec P 0) ∨ aligned (sideVec P j) (sideVec P 1) ∨
    f=.hex ∧ aligned (sideVec P j) (sideVec P 1-sideVec P 0) := by
  let n : ℤ := order f
  have period : Function.Periodic (sideVec P) n := by
    intro x
    have h (t : ℤ) : P.vertex (t+n)=P.vertex t := by cases f <;> exact P.period t
    simp [sideVec,show x+n+1=x+1+n by omega,h]
  have red : sideVec P (j%n)=sideVec P j :=
    ((period.int_mul (j/n)) (j%n)).symm.trans (congrArg _ (Int.emod_add_ediv_mul j n))
  rw [←red]
  generalize m_def : j%n = m
  have bounds : 0≤m ∧ m<n := by rw [←m_def]; exact ⟨Int.emod_nonneg _ (by rcases kind with rfl|rfl <;> decide),
    Int.emod_lt_of_pos _ (by rcases kind with rfl|rfl <;> decide)⟩
  rcases kind with rfl|rfl
  · change 0≤m ∧ m<4 at bounds
    have opp (t : ℤ) : sideVec P (t+2)= -sideVec P t := opposite_delta P (Or.inl rfl) t
    have b0 := opp 0; have b1 := opp 1
    norm_num at b0 b1
    obtain ⟨lo,hi⟩ := bounds
    interval_cases m <;> simp [aligned,b0,b1]
  · change 0≤m ∧ m<6 at bounds
    have opp (t : ℤ) : sideVec P (t+3)= -sideVec P t := opposite_delta P (Or.inr rfl) t
    have b0 := opp 0; have b1 := opp 1; have b2 := opp 2
    norm_num at b0 b1 b2
    obtain ⟨lo,hi⟩ := bounds
    interval_cases m <;> simp [aligned,b0,b1,b2,hex_third P]

variable {I : Type*} [Finite I] (C : CellData I)

/-- A wall hitting the facet has one of the cyclic side directions of *any*
measured parametrization of that facet. -/
theorem facet_direction (w : Walls C) {i : I} {p : Point} (contact : p∈facets C.rows i)
    (hit : probe C w p=0) {f} (P : CyclicPolygon f) (kind : even f) (face : P.body=facets C.rows i) :
    ∃ j : ℤ, aligned (normal C w) (sideVec P j) := by
  obtain ⟨g,Q,kq,qf,al⟩ := measured_facet_wall C w contact hit
  have same : Q.vertices=P.vertices := by ext x; rw [←Q.peaks,←P.peaks,qf,face]
  have small : 1<order g := by rcases kq with rfl|rfl <;> decide
  obtain ⟨idx,eq⟩ := same ▸ (show Q.vertex 0∈Q.vertices from ⟨⟨0,by omega⟩,rfl⟩)
  let n : ℤ := idx.val
  let R := shifted P n
  have rf := (shifted_body P n).trans face
  have root : R.vertex 0=Q.vertex 0 := by simpa [R,shifted,n,CyclicPolygon.point] using eq
  have v1 : Q.vertex 1∈R.vertices :=
    R.peaks.mp ((qf.trans rf.symm) ▸ Q.peak_point ⟨1,small⟩)
  obtain ⟨idx2,last⟩ := v1
  have chord : pairing (R.vertex 0) (R.point idx2)=pairing (R.vertex 0) (R.vertex 1) := by
    rw [C.length i _ _ ⟨f,R,kind,rf,rfl,rfl⟩,root,last,C.length i _ _ ⟨g,Q,kq,qf,rfl,rfl⟩]
  have start : P.vertex n=Q.vertex 0 := eq
  rcases adjacent_chord R kind idx2 chord with next|prev
  · have e : P.vertex (n+1)=Q.vertex 1 := next.symm.trans last
    exact ⟨n,by simpa [sideVec,start,e] using aligned_symm al⟩
  · have e : P.vertex (n-1)=Q.vertex 1 := prev.symm.trans last
    refine ⟨n-1,aligned_comp (aligned_symm al) (Or.inr ?_)⟩
    simp [sideVec,e,start,delta]

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.side_list
#print axioms SquareHex.NativeSites.facet_direction
