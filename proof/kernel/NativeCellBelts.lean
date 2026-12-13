import NativeWallBoundary

/-! The belt of opposite native edges fills the entire boundary trace of
its physical bisector. Inputs use the finite supporting halfspaces of a
single compact native cell and its polygon-side incidence. -/
namespace SquareHex.NativeBelt
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.Section
noncomputable section
variable {I : Type*}

def affineRow (l : R4) : Triple →ᵃ[ℝ] ℝ :=
  let lin : Triple →ₗ[ℝ] ℝ := {
    toFun := fun q => l 0*q.1+l 1*q.2.1+l 2*q.2.2
    map_add' := by intro x y; dsimp; ring
    map_smul' := by intro t x; dsimp; ring }
  AffineMap.const ℝ Triple (l 3) + lin.toAffineMap

theorem row_at (l : R4) (p : Point) : affineRow l (flat p) = value l p * radius p := by
  rw [value_scale,affineLinear]; dsimp [affineRow,flat,xyz,V.dot]; ring

def facets (h : I → R4) (i : I) : Cell :=
  {x | flat x ∈ poly (fun j => affineRow (h j)) ∧ affineRow (h i) (flat x)=0}

def Named (F : I → Cell) (i : I) (a b : Point) := ∃ f, ∃ P : CyclicPolygon f,
  even f ∧ P.body=F i ∧ P.vertex 0=a ∧ P.vertex 1=b

/-- Ordinary side incidence. A facet containing both endpoints of a native
side has that same side in its boundary, with a choice of cyclic indexing. -/
def SharedSides (F : I → Cell) := ∀ i j a b, Named F i a b → a ∈ F j → b ∈ F j → Named F j a b

inductive Reach (F : I → Cell) (a b : Point) : Point → Point → Prop
  | start : Reach F a b a b
  | opposite {u v} {i : I} {f} (P : CyclicPolygon f) (k : even f)
      (face : P.body=F i) (first : P.vertex 0=u) (last : P.vertex 1=v) (prior : Reach F a b u v) :
      Reach F a b (P.vertex (halfOrder f)) (P.vertex (halfOrder f+1))

theorem Reach.wall {F : I → Cell} {a b u v} (h : Reach F a b u v) : bisector u v=bisector a b := by
  induction h with
  | start => rfl
  | opposite P k _ first last _ prev =>
    apply Eq.trans _ prev
    rw [←first,←last]
    exact same_bisector (Or.inr (by simpa using opposite_delta P k 0))

def reached (F : I → Cell) (a b : Point) (i : I) := ∃ u v, Reach F a b u v ∧ Named F i u v

private theorem overlaps {h : I → R4} (shared : SharedSides (facets h)) {a b : Point} {i j : I}
    (ri : reached (facets h) a b i) {x : Point} (xi : x ∈ facets h i)
    (xj : x ∈ facets h j) (onWall : x ∈ bisector a b) : reached (facets h) a b j := by
  obtain ⟨u,v,r,f,P,k,face,p0,p1⟩ := ri
  have pp (n : ℤ) : P.vertex n ∈ facets h i := face ▸ P.vertex_in_body n
  have test (y : Point) (hy : y ∈ P.body) : value (h j) y ≤ 0 := by
    have mem : y ∈ facets h i := face ▸ hy
    have le := mem.1 j
    rw [row_at] at le
    exact le_of_not_gt (fun pos => (mul_pos pos (radius_pos y)).not_ge le)
  have zero : value (h j) x = 0 := by
    have z := xj.2; rw [row_at,mul_eq_zero] at z; exact z.resolve_right (radius_pos x).ne'
  have side (n : ℤ) (eq : value (h j) (P.vertex n)=0) : P.vertex n ∈ facets h j :=
    ⟨(pp n).1,by rw [row_at,eq,zero_mul]⟩
  have cut : x ∈ P.body ∩ bisector (P.vertex 0) (P.vertex 1) :=
    ⟨face.symm ▸ xi,by rw [p0,p1,r.wall]; exact onWall⟩
  rcases support_contact P k (h j) test cut zero with h0|h1
  · exact ⟨u,v,r,shared i j u v ⟨f,P,k,face,p0,p1⟩ (p0 ▸ side _ h0.1) (p1 ▸ side _ h0.2)⟩
  · let t := halfOrder f
    have named : Named (facets h) i (P.vertex t) (P.vertex (t+1)) :=
      ⟨f,shifted P t,k,(shifted_body P t).trans face,by simp [shifted],rfl⟩
    exact ⟨_,_,Reach.opposite P k face p0 p1 r,shared i j _ _ named (side _ h1.1) (side _ h1.2)⟩

/-- Every facet hit by an edge's actual ambient bisector is reached by
following opposite edges through the measured facets. Conversely every
reached facet is hit. No belt, plane-section graph or wall list is supplied. -/
theorem all_cut_facets [Finite I] (h : I → R4) (shared : SharedSides (facets h))
    (compact : IsCompact (poly (fun i => affineRow (h i))))
    (boundedBall : poly (fun i => affineRow (h i)) ⊆ ball)
    {o : Triple} (inside : ∀ i, affineRow (h i) o < 0)
    {root j : I} {a b : Point} (edge : Named (facets h) root a b) :
    ((facets h j ∩ bisector a b).Nonempty) ↔ reached (facets h) a b j := by
  classical
  let A := fun i => affineRow (h i)
  let w := affineRow (row a b)
  let T := boundary A ∩ {v | w v = 0}
  let trace := fun i => {z : Triple | z ∈ poly A ∧ A i z=0 ∧ w z=0}
  have closed (i : I) : IsClosed (trace i) := by
    have cp : IsClosed (poly A) := by
      have e : poly A = ⋂ i, {z | A i z ≤ 0} := by ext; simp [poly]
      exact e ▸ isClosed_iInter (fun i => isClosed_le (A i).continuous_of_finiteDimensional continuous_const)
    exact cp.inter ((isClosed_eq (A i).continuous_of_finiteDimensional continuous_const).inter
      (isClosed_eq w.continuous_of_finiteDimensional continuous_const))
  have wallAt (p : Point) : w (flat p)=0 ↔ p ∈ bisector a b := by
    change affineRow (row a b) (flat p)=0 ↔ pairing p a=pairing p b
    rw [row_at,wall_value,mul_eq_zero]
    constructor
    · intro h; exact (sub_eq_zero.mp (h.resolve_right (radius_pos p).ne')).symm
    · intro h; exact Or.inl (sub_eq_zero.mpr h.symm)
  have inT {i} {x} (mem : x ∈ trace i) : x ∈ T := ⟨⟨mem.1,i,mem.2.1⟩,mem.2.2⟩
  have realization (i : I) (p : Point) : flat p ∈ trace i ↔ p ∈ facets h i ∩ bisector a b := by
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    rw [←wallAt]; tauto
  have atMid {i u v} (n : Named (facets h) i u v) (hit : Reach (facets h) a b u v) :
      flat (midpoint u v) ∈ trace i := by
    obtain ⟨f,P,k,eq,p0,p1⟩ := n
    have mem := hull_contains
      ({midpoint (P.vertex 0) (P.vertex 1), midpoint (P.vertex (halfOrder f)) (P.vertex (halfOrder f+1))})
      (p := midpoint (P.vertex 0) (P.vertex 1)) (by simp)
    rw [←face_section P k,eq,p0,p1,hit.wall] at mem
    exact (realization i _).mpr mem
  obtain ⟨f,P,k,face,p0,p1⟩ := edge
  have seed : Named (facets h) root a b := ⟨f,P,k,face,p0,p1⟩
  have mid := atMid seed (.start)
  have pa : a ∈ facets h root := p0 ▸ face ▸ P.vertex_in_body 0
  have pb : b ∈ facets h root := p1 ▸ face ▸ P.vertex_in_body 1
  have edgeLen : 1 < pairing a b := by
    simpa only [p0,p1] using edge_strict P k
  have plus : 0 < w (flat a) := by
    change 0 < affineRow _ _; rw [row_at,wall_value,pair_self]; exact mul_pos (sub_pos.mpr edgeLen) (radius_pos _)
  have minus : w (flat b) < 0 := by
    change affineRow _ _ < 0; rw [row_at,wall_value,pair_self,pair_sym b a]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr edgeLen) (radius_pos _)
  have conn : IsPreconnected T := cut_boundary A w compact inside pb.1 pa.1 minus plus
  let G := reached (facets h) a b
  let good := ⋃ i : {j // G j}, trace i.val
  let bad := ⋃ i : {j // ¬G j}, trace i.val
  have cover : T ⊆ good ∪ bad := by
    rintro z ⟨⟨pz,i,act⟩,onw⟩
    have mz : z ∈ trace i := ⟨pz,act,onw⟩
    by_cases g : G i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,g⟩,mz⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,g⟩,mz⟩)
  constructor
  · rintro ⟨p,pin⟩
    by_contra out
    have goodHit : (T ∩ good).Nonempty := ⟨_,inT mid, mem_iUnion.mpr ⟨⟨root,a,b,.start,seed⟩,mid⟩⟩
    have trj := (realization j p).mpr pin
    have badHit : (T ∩ bad).Nonempty := ⟨_,inT trj,mem_iUnion.mpr ⟨⟨j,out⟩,trj⟩⟩
    obtain ⟨z,_,zg,zb⟩ := isPreconnected_closed_iff.mp conn good bad
      (isClosed_iUnion_of_finite (fun i => closed i.val)) (isClosed_iUnion_of_finite (fun i => closed i.val))
      cover goodHit badHit
    obtain ⟨i,zi⟩ := mem_iUnion.mp zg
    obtain ⟨j,zj⟩ := mem_iUnion.mp zb
    let x := kleinEquiv.symm ⟨z,boundedBall zi.1⟩
    have e : flat x=z := rfl
    have xi := (realization i.val x).mp (e.symm ▸ zi)
    have xj := (realization j.val x).mp (e.symm ▸ zj)
    exact j.property (overlaps shared i.property xi.1 xj.1 xi.2)
  · rintro ⟨u,v,r,n⟩
    exact ⟨_,(realization j _).mp (atMid n r)⟩

end
end SquareHex.NativeBelt

#print axioms SquareHex.NativeBelt.Reach.wall
#print axioms SquareHex.NativeBelt.all_cut_facets
