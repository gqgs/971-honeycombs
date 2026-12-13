import NativeGroupingRecovery
import KleinPatchCoverage

/-! Soundness of finite separating-plane, face-label and outer-facet
tests for placed native groupings in the true Klein affine chart. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

/-- Each row points inward on the first vertex set and outward on the
second. Its zero face retains all and only the surviving generators. -/
def PairRows (S T : Set Triple) :=
  ∃ n : ℕ, ∃ f : Fin n → Triple →ᵃ[ℝ] ℝ,
    (∀ i x, x∈S → 0≤f i x) ∧ (∀ i x, x∈T → f i x≤0) ∧
    ∀ x∈S, (∀ i, f i x=0) → x∈T

theorem pair_bound {S T : Set Triple} (rows : PairRows S T) :
    convexHull ℝ S ∩ convexHull ℝ T=convexHull ℝ (S∩T) := by
  obtain ⟨n,f,pos,neg,keep⟩ := rows
  let L : Triple →ᵃ[ℝ] ℝ := ∑ i,f i
  have ev (x : Triple) : L x=∑ i,f i x := by
    change (∑ i∈Finset.univ,f i) x=∑ i∈Finset.univ,f i x
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert a t h ih => rw [Finset.sum_insert h,Finset.sum_insert h]; exact congrArg (f a x+·) ih
  have lpos (x) (h : x∈S) : 0≤L x := ev x ▸ Finset.sum_nonneg (fun i _=>pos i x h)
  have lneg (x) (h : x∈T) : L x≤0 := ev x ▸ Finset.sum_nonpos (fun i _=>neg i x h)
  have zp : S∩{x | L x=0}⊆S∩T := by
    intro x ⟨hx,z⟩
    have h : ∑ i,f i x=0 := (ev x).symm.trans z
    exact ⟨hx,keep x hx (fun i=>Finset.sum_eq_zero_iff_of_nonneg (fun j _=>pos j x hx) |>.mp h i (Finset.mem_univ _))⟩
  apply Set.Subset.antisymm
  · intro x ⟨a,b⟩
    have l : 0≤L x := convexHull_min (show S⊆{y|0≤L y} from lpos) ((convex_Ici (0:ℝ)).affine_preimage L) a
    have r : L x≤0 := convexHull_min (show T⊆{y|L y≤0} from lneg) ((convex_Iic (0:ℝ)).affine_preimage L) b
    exact convexHull_mono zp (SquareHex.Patch.zero_face S L lpos ▸ (show x∈convexHull ℝ S∩{y|L y=0} from ⟨a,le_antisymm r l⟩))
  · exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

variable {I J : Type*} (C : CellData I) (D : CellData J)

/-- Finite incidence labels of the common generators. A common polygon
uses one list of actual measured vertices for the two named faces. -/
def FaceLabelTest (V : Set Point) := V=∅ ∨
  (∃ v, V={v} ∧ Vertex C v) ∨ (∃ u v, V={u,v} ∧ Edge C u v ∧ Edge D u v) ∨
  (∃ i j f, ∃ Q : CyclicPolygon f, Q.body=facets C.rows i ∧ Q.body=facets D.rows j ∧ V=Q.vertices)

theorem contact_of_rows {S T : Set Point} (src : nativeBody C=convexHull ℝ (flat '' S))
    (dst : nativeBody D=convexHull ℝ (flat '' T))
    (checks : PairRows (flat '' S) (flat '' T) ∨ PairRows (flat '' T) (flat '' S))
    (kind : FaceLabelTest C D (S∩T)) {p : Point}
    (cp : flat p∈nativeBody C) (dp : flat p∈nativeBody D) : Contact C D p := by
  have atBoth : flat p∈convexHull ℝ (flat '' S ∩ flat '' T) := by
    rcases checks with forward|back
    · exact pair_bound forward ▸ (show flat p∈convexHull ℝ (flat '' S) ∩ convexHull ℝ (flat '' T) from ⟨src ▸ cp,dst ▸ dp⟩)
    · rw [inter_comm]; exact pair_bound back ▸ (show flat p∈convexHull ℝ (flat '' T) ∩ convexHull ℝ (flat '' S) from ⟨dst ▸ dp,src ▸ cp⟩)
  rw [←Set.image_inter flat_inj] at atBoth
  rcases kind with e|⟨v,e,vert⟩|⟨u,v,e,l,r⟩|⟨i,j,f,Q,l,r,e⟩
  · simp [e] at atBoth
  · simp only [e,image_singleton,convexHull_singleton,mem_singleton_iff] at atBoth
    exact .vertex (flat_inj atBoth ▸ vert)
  · rw [e,image_insert_eq,image_singleton,convexHull_pair] at atBoth
    exact .edge u v l r atBoth
  · rw [e,←flat_facet_hull C Q l] at atBoth
    obtain ⟨v,hv,eq⟩ := atBoth
    exact .facet i j (l.symm.trans r) (flat_inj eq ▸ hv)

theorem outer_facet_of_vertices {S : Set Point} (src : nativeBody C=convexHull ℝ (flat '' S))
    (i : I) {j : J} {f} (Q : CyclicPolygon f) (face : Q.body=facets D.rows j)
    (zero : {v∈S | affineRow (C.rows i) (flat v)=0}=Q.vertices) :
    facets C.rows i=facets D.rows j := by
  let l := affineRow (C.rows i)
  have sup (x) (hx : x∈flat '' S) : 0≤(-l) x := neg_nonneg.mpr ((src.symm ▸ subset_convexHull ℝ _ hx) i)
  have z : flat '' S ∩ {y|(-l) y=0}=flat '' Q.vertices := by
    rw [←zero]
    ext y; constructor
    · rintro ⟨⟨v,hv,rfl⟩,on⟩; exact ⟨v,⟨hv,by simpa [l] using on⟩,rfl⟩
    · rintro ⟨v,⟨hv,on⟩,rfl⟩; exact ⟨⟨v,hv,rfl⟩,by simpa [l] using on⟩
  have cut := SquareHex.Patch.zero_face (flat '' S) (-l) sup
  rw [←src,z,←flat_facet_hull D Q face] at cut
  ext p
  change (flat p∈nativeBody C ∧ l (flat p)=0) ↔ _
  constructor
  · rintro ⟨hp,hz⟩
    have z : flat p∈flat '' facets D.rows j := cut ▸ (show flat p∈nativeBody C∩{y|(-l) y=0} from ⟨hp,by simp [hz]⟩)
    obtain ⟨q,hq,eq⟩ := z
    exact flat_inj eq ▸ hq
  · intro h
    have z : flat p∈nativeBody C∩{y|(-l) y=0} := cut.symm ▸ mem_image_of_mem flat h
    exact ⟨z.1,by simpa using z.2⟩

/-- Finite sufficient conditions for recovering a concrete placed
component. Coverage, actual face-to-face contacts, exterior polygon
ownership and equality with the original grouping are conclusions.
The real H/V descriptions and metric prototype labels are inputs. -/
theorem recover_checked_grouping {A N : Type*} {J' : A → Type*} [Finite I] [Finite A] [Finite N]
    [∀ a, Finite (J' a)] (atoms : (a : A)→CellData (J' a)) (R : SquareHex.Patch.Data A N Triple)
    (V : A → Finset Point) {base : Point} (anchor : Vertex C base)
    (body : nativeBody C=convexHull ℝ (flat '' (⋃ a, (V a : Set Point))))
    (placed : ∀ a, nativeBody (atoms a)=SquareHex.Patch.atom R a)
    (hulls : ∀ a, nativeBody (atoms a)=convexHull ℝ (flat '' (V a : Set Point)))
    (seed : ∃ a x, ∀ i, R.uses a i → 0<SquareHex.Patch.sideValue R a i x)
    (proper : ∀ i, ∃ z, R.wall i z≠0)
    (distinct : ∀ i j, i≠j → ∃ z, R.wall i z=0 ∧ R.wall j z≠0)
    (sides : ∀ a i, R.uses a i → SquareHex.Patch.vertexTest R (fun b=>flat '' (V b : Set Point)) a i)
    (pairs : ∀ a b, a≠b →
      (PairRows (flat '' (V a : Set Point)) (flat '' (V b : Set Point)) ∨
       PairRows (flat '' (V b : Set Point)) (flat '' (V a : Set Point))) ∧
      FaceLabelTest (atoms a) (atoms b) ((V a : Set Point) ∩ (V b : Set Point)))
    (outer : ∀ i, ∃ a j f, ∃ Q : CyclicPolygon f, Q.body=facets (atoms a).rows j ∧
      {v∈⋃ t,(V t : Set Point) | affineRow (C.rows i) (flat v)=0}=Q.vertices)
    (models : ∀ a, ∃ k q, 1<q ∧ MetricSolid k q (nativeBody (atoms a))) :
    fullBlocks C base=range (fun a=>nativeBody (atoms a)) := by
  classical
  apply recover_model_grouping C atoms anchor _ models
  constructor
  · let F := fun a=>(V a).image flat
    have eq (a) : (F a : Set Triple)=flat '' (V a : Set Point) := Finset.coe_image
    have cover := SquareHex.Patch.finite_vertex_coverage R F (fun a=>(placed a).symm.trans
      ((hulls a).trans (congrArg (convexHull ℝ) (eq a).symm))) seed proper distinct
      (fun a i ui=>by simpa only [eq] using sides a i ui)
    simpa only [SquareHex.Patch.body,←placed,eq,body,Set.image_iUnion] using cover
  · intro a b ne p hp hq
    exact contact_of_rows _ _ (hulls a) (hulls b) (pairs a b ne).1 (pairs a b ne).2 hp hq
  · intro i
    obtain ⟨a,j,f,Q,face,zero⟩ := outer i
    exact ⟨a,j,outer_facet_of_vertices C (atoms a) body i Q face zero⟩

/-- The measured cyclic face yields the rank-zero flag update and its
across-corner distance entry. The multiplier is 1 on a square and 2
on a hexagon, exactly the selector used by the mixed archive. -/
theorem face_flag_step {f} (Q : CyclicPolygon f) (kind : even f) :
    let o := Q.vertex 0
    let x := Q.vertex 1
    let y := Q.vertex (-1)
    let m : ℝ := integerStep f
    unitLift (Q.vertex 2)=unitLift y+m • (unitLift x-unitLift o) ∧
    pairing x y=pairing o x+m*(pairing o x-1) := by
  dsimp only
  have step := Q.next_lift (-1)
  norm_num at step
  have raw : unitLift (Q.vertex 2)=unitLift (Q.vertex (-1))+(integerStep f:ℝ) • delta (Q.vertex 0) (Q.vertex 1) := by
    rw [step,delta,smul_sub]; abel
  refine ⟨raw,?_⟩
  have side : pairing (Q.vertex 0) (Q.vertex (-1))=pairing (Q.vertex 0) (Q.vertex 1) := by
    rw [Q.chord,Q.chord]; simp [neg_div]
  have unit (z : ℤ) : lor (unitLift (Q.vertex z)) (unitLift (Q.vertex z))=1 := (lift_pair _ _).trans (pair_self _)
  have n := unit 2
  rw [raw] at n
  simp only [delta,lor_add_left,lor_smul_left,lor_sub_left,map_add,map_smul,map_sub,smul_eq_mul,
    show ∀ v w, lor (unitLift v) (unitLift w)=pairing v w from lift_pair,pair_self,
    pair_sym (Q.vertex (-1)) (Q.vertex 1),pair_sym (Q.vertex (-1)) (Q.vertex 0),pair_sym (Q.vertex 1) (Q.vertex 0),side] at n
  rcases kind with rfl|rfl <;> norm_num [integerStep] at n ⊢ <;> linarith only [n]

/-- Two physical fourth vertices with identical three shared-frame
distances on one strict side coincide. The three lifts and a non-null
orthogonal normal must span the full ambient space. -/
theorem seam_tip_unique (v : Fin 3 → Point) {n : R4} (nz : lor n n≠0)
    (ort : ∀ i, lor n (unitLift (v i))=0)
    (span : Submodule.span ℝ (insert n (range (fun i=>unitLift (v i))))=⊤)
    {p q : Point} (dist : ∀ i, pairing p (v i)=pairing q (v i))
    (side : 0<lor n (unitLift p)*lor n (unitLift q)) : p=q := by
  let d := unitLift p-unitLift q
  let t := lor d n / lor n n
  let z := d-t • n
  have van : lor z=0 := by
    apply LinearMap.ext_on span
    intro x hx
    rcases hx with e|⟨i,e⟩
    · subst x
      change lor (d-t • n) n=0
      rw [lor_sub_left,lor_smul_left,div_mul_cancel₀ _ nz,sub_self]
    · subst x
      change lor (d-t • n) (unitLift (v i))=0
      rw [lor_sub_left,lor_smul_left,ort,mul_zero,sub_zero]
      change lor (unitLift p-unitLift q) _=0
      rw [lor_sub_left,show ∀ a b, lor (unitLift a) (unitLift b)=pairing a b from lift_pair,show lor (unitLift q) (unitLift (v i))=_ from lift_pair q (v i),dist,sub_self]
  have eq : d=t • n := sub_eq_zero.mp (null_tangent (v 0) (DFunLike.congr_fun van _) (DFunLike.congr_fun van _))
  have zero : lor d (unitLift p+unitLift q)=0 := by
    simp only [d,lor_sub_left,map_add,show ∀ a b,lor (unitLift a) (unitLift b)=pairing a b from lift_pair,pair_self,pair_sym q p]; ring
  rw [eq,lor_smul_left,map_add] at zero
  have off : lor n (unitLift p)+lor n (unitLift q)≠0 := by
    rcases mul_pos_iff.mp side with ⟨a,b⟩|⟨a,b⟩ <;> linarith
  apply unitLift_inj
  apply sub_eq_zero.mp
  simpa only [(mul_eq_zero.mp zero).resolve_right off,zero_smul] using eq

/-- The spanning condition at a genuine square or hexagonal face
follows from its measured corner Gram matrix. -/
theorem measured_seam_unique {f} (Q : CyclicPolygon f) (kind : even f) {n : R4}
    (ort : ∀ z∈({Q.vertex 0,Q.vertex 1,Q.vertex (-1)} : Set Point),lor n (unitLift z)=0)
    {p q : Point} (dist : ∀ z∈({Q.vertex 0,Q.vertex 1,Q.vertex (-1)} : Set Point),pairing p z=pairing q z)
    (side : 0<lor n (unitLift p)*lor n (unitLift q)) : p=q := by
  let o := Q.vertex 0
  let x := Q.vertex 1
  let y := Q.vertex (-1)
  let v : Fin 3 → Point := ![o,x,y]
  let frame : Fin 4 → R4 := ![unitLift o,unitLift x,unitLift y,n]
  have ov (i : Fin 3) : v i∈({o,x,y}:Set Point) := by fin_cases i <;> simp [v]
  have on (i : Fin 3) := ort _ (ov i)
  have nz : lor n n≠0 := by
    intro z
    have e := null_tangent o (on 0) z
    simp only [e,show lor 0 (unitLift p)=0 by rw [lor_comm,map_zero],zero_mul,lt_irrefl] at side
  have oo := ort o (by simp [o])
  have xx := ort x (by simp [x])
  have yy := ort y (by simp [y])
  let b := pairing o x
  let m : ℝ := integerStep f
  have bo : 1<b := edge_strict Q kind
  have byv : pairing o y=b := by dsimp [o,y,b,x]; rw [Q.chord,Q.chord]; simp [neg_div]
  have zval : pairing x y=b+m*(b-1) := (face_flag_step Q kind).2
  have scale : 0<2*b+1-m := by rcases kind with rfl|rfl <;> norm_num [m,integerStep] <;> linarith
  have mp : 0<m := by rcases kind with rfl|rfl <;> norm_num [m,integerStep]
  have high : 1<pairing x y := by rw [zval]; linarith only [bo,mul_pos mp (sub_pos.mpr bo)]
  have li : LinearIndependent ℝ frame := by
    apply Fintype.linearIndependent_iff.mpr
    intro c comb
    have form (u : R4) : c 0*lor u (unitLift o)+c 1*lor u (unitLift x)+c 2*lor u (unitLift y)+c 3*lor u n=0 := by
      have h := congrArg (lor u) comb
      simpa [Fin.sum_univ_four,frame,map_add,map_smul] using h
    have hn := form n
    rw [oo,xx,yy] at hn
    have cn : c 3=0 := (mul_eq_zero.mp (by simpa using hn : c 3*lor n n=0)).resolve_right nz
    have ho := form (unitLift o); have hx := form (unitLift x); have hy := form (unitLift y)
    simp only [cn,zero_mul,add_zero,show ∀ a z,lor (unitLift a) (unitLift z)=pairing a z from lift_pair,
      pair_self,mul_one,pair_sym x o,pair_sym y o,pair_sym y x,byv] at ho hx hy
    change c 0+c 1*b+c 2*b=0 at ho
    have diff : (c 2-c 1)*(pairing x y-1)=0 := by linarith only [hx,hy]
    have c21 := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right (sub_pos.mpr high).ne')
    rw [c21] at ho hx
    have c0 : c 0= -2*b*c 1 := by linarith only [ho]
    change c 0*b+c 1+c 1*pairing x y=0 at hx
    rw [c0,zval] at hx
    have zero : c 1*((b-1)*(2*b+1-m))=0 := by linarith only [hx]
    have c1 := (mul_eq_zero.mp zero).resolve_right (mul_pos (sub_pos.mpr bo) scale).ne'
    intro i; fin_cases i <;> simp_all
  have span := li.span_eq_top_of_card_eq_finrank' (by simp)
  have sub : range frame⊆insert n (range (fun i=>unitLift (v i))) := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Or.inr ⟨0,rfl⟩
    · exact Or.inr ⟨1,rfl⟩
    · exact Or.inr ⟨2,rfl⟩
    · exact Or.inl rfl
  exact seam_tip_unique v nz on (top_unique (span ▸ Submodule.span_mono sub)) (fun i=>dist _ (ov i)) side

/-- The marked prism frame of the explicit rank-zero return in the
first metric-40 graph. Coordinates are doubled simple-root codes. -/
def loopCodes (after : Bool) : Fin 4 → SquareHex.RootCodes.Z3 :=
  if after then ![(0,-2,-1),(-2,-2,-1),(2,0,-1),(0,-2,1)]
  else ![(-2,-2,-1),(0,-2,-1),(-2,0,-1),(-2,-2,1)]

private theorem loop_valid : ∀ (b : Bool) (i : Fin 4), loopCodes b i∈SquareHex.RootCodes.modelVertices .prism := by decide
def loopPoint (q : ℝ) (b : Bool) (i : Fin 4) := prototypePoint .prism q ⟨loopCodes b i,loop_valid b i⟩

private def loopDistance (b : Bool) (i j : Fin 4) :=
  let d := loopCodes b i-loopCodes b j
  SquareHex.RootCodes.ip (SquareHex.RootCodes.gram .prism) d d

/-- A self-loop of the quotient really can carry a nonidentity ambient
frame motion. The measured root and its rank-zero successor are distinct
physical frames on the exact centered prism for every positive size. -/
theorem physical_quotient_loop {q : ℝ} (positive : 1<q) :
    ∃ g : Motion, (∀ i, g.toEquiv (loopPoint q false i)=loopPoint q true i) ∧
    g.toEquiv (loopPoint q false 0)≠loopPoint q false 0 := by
  have table : ∀ i j,loopDistance false i j=loopDistance true i j := by decide
  have metric (b i j) : pairing (loopPoint q b i) (loopPoint q b j)=1+(q-1)/8*(loopDistance b i j:ℝ) :=
    prototype_metric positive .prism _ _
  obtain ⟨g,h⟩ := finite_congruence (loopPoint q false) (loopPoint q true)
    (fun i j=>by rw [metric,metric,table])
  refine ⟨g,h,?_⟩
  rw [h 0]
  have entry : loopDistance false 0 1=8 := by decide
  have e := metric false 0 1
  rw [entry] at e
  intro fixed
  change loopPoint q false 1=loopPoint q false 0 at fixed
  rw [fixed,pair_self] at e; push_cast at e; linarith only [e,positive]

/-- The two fourth/third-site changes are exactly the stored prism
rank-zero integer transform, including both signs of the displacement. -/
theorem quotient_loop_columns (q : ℝ) :
    let X := fun b i=>unitLift (loopPoint q b i)
    X true 0=X false 1 ∧ X true 1=X false 0 ∧
    X true 2=X false 2+(2:ℝ) • (X false 1-X false 0) ∧
    X true 3=X false 3+(X false 1-X false 0) := by
  refine ⟨rfl,rfl,?_,?_⟩ <;> funext j <;> fin_cases j <;>
    simp [loopPoint,prototype_lift,prototypeLift,spatial,loopCodes,four] <;> ring

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.pair_bound
#print axioms SquareHex.NativeSites.contact_of_rows
#print axioms SquareHex.NativeSites.outer_facet_of_vertices
#print axioms SquareHex.NativeSites.recover_checked_grouping

/-- info: 'SquareHex.NativeSites.face_flag_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.NativeSites.face_flag_step

/-- info: 'SquareHex.NativeSites.seam_tip_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.NativeSites.seam_tip_unique

/-- info: 'SquareHex.NativeSites.measured_seam_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.NativeSites.measured_seam_unique

/-- info: 'SquareHex.NativeSites.physical_quotient_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.NativeSites.physical_quotient_loop

/-- info: 'SquareHex.NativeSites.quotient_loop_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.NativeSites.quotient_loop_columns
