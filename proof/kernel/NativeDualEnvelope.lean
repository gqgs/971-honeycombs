import NativeDualSeparation

/-! A max-min certificate for coverage of the native cell by physical
empty-sphere blocks. The target point is fixed, the observer varies. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

variable {I : Type*} [Finite I] (C : CellData I)

theorem physical_finite (a : Point) : (physicalSites C a).Finite := by
  let f := chamberSite C a
  apply ((finite_range f).preimage unitLift_inj.injOn).subset
  rintro q ⟨s,_,hs⟩; exact ⟨s,hs⟩

/-- At an optimal observer no single Lorentz perturbation can improve
all closest site ratios while entering every active native halfspace. -/
theorem optimal_observer {A : Set Point} (fin : A.Finite) (ne : A.Nonempty) (y : Point) :
    ∃ p : Point, flat p∈nativeBody C ∧ ∃ m : ℝ, 0<m ∧ ∀ V : R4,
      (∀ i, affineRow (C.rows i) (flat p)=0 → evalRow (C.rows i) V<0) →
      (∀ q∈nearestSet A p, 0<lor V (unitLift q)-m*lor V (unitLift y)) → False := by
  classical
  let K := nativeBody C
  let T := fin.toFinset
  have tn : T.Nonempty := by obtain ⟨q,hq⟩ := ne; exact ⟨q,fin.mem_toFinset.mpr hq⟩
  let b := raw (unitLift y)
  let f (q : Point) := raw (unitLift q)
  let H (x : Triple) := T.inf' tn (fun q => f q x / b x)
  have pos (q : Point) {x} (hx : x∈K) : 0<raw (unitLift q) x := by
    let p := kleinEquiv.symm ⟨x,C.inBall hx⟩
    change 0<raw (unitLift q) (flat p)
    rw [raw_metric]; exact mul_pos (radius_pos _) (div_pos (ChamberNearest.Klein.mixedPositive _ _) (mul_pos (radius_pos _) (radius_pos _)))
  have cont : ContinuousOn H K := ContinuousOn.finset_inf'_apply tn (fun q _ =>
    (f q).continuous_of_finiteDimensional.continuousOn.div b.continuous_of_finiteDimensional.continuousOn
      (fun x hx => (pos y hx).ne'))
  obtain ⟨x,hx,maximal⟩ := C.compact.exists_isMaxOn (show K.Nonempty from ⟨C.interiorPoint,fun i => (C.strict i).le⟩) cont
  let p := kleinEquiv.symm ⟨x,C.inBall hx⟩
  let m := H x
  have bp : 0<b x := pos y hx
  have mp : 0<m := (Finset.lt_inf'_iff tn).mpr (fun q _ => div_pos (pos q hx) bp)
  have bound {q} (hq : q∈A) : 0≤f q x-m*b x := sub_nonneg.mpr ((le_div_iff₀ bp).mp (Finset.inf'_le _ (fin.mem_toFinset.mpr hq)))
  have nearest {q} (hq : q∈A) (zero : f q x-m*b x=0) : q∈nearestSet A p := by
    refine ⟨hq,fun r hr => ?_⟩
    have cmp : f q x≤f r x := by linarith only [zero,bound hr]
    change raw (unitLift q) (flat p) ≤ raw (unitLift r) (flat p) at cmp
    rw [raw_metric,raw_metric] at cmp
    exact (mul_le_mul_iff_right₀ (radius_pos p)).mp cmp
  refine ⟨p,hx,m,mp,?_⟩
  intro V inward increase
  let test : I ⊕ A → Triple →ᵃ[ℝ] ℝ := Sum.elim (fun i => -affineRow (C.rows i)) (fun q => f q.val - m • b)
  have weak (i) : 0≤test i x := by
    cases i with
    | inl i => exact neg_nonneg.mpr (hx i)
    | inr q => exact bound q.property
  have inc (i) (active : test i x=0) : 0<(test i).linear (tangent V x) := by
    cases i with
    | inl i =>
      change -(affineRow (C.rows i) x)=0 at active
      have h := neg_eq_zero.mp active
      change 0< -((affineRow (C.rows i)).linear (tangent V x))
      rw [tangent_row,h,mul_zero,sub_zero]
      exact neg_pos.mpr (inward i h)
    | inr q =>
      change f q.val x-m*b x=0 at active
      change 0<(raw (unitLift q.val)).linear (tangent V x)-m*(raw (unitLift y)).linear (tangent V x)
      rw [tangent_raw,tangent_raw]
      have up := increase q.val (nearest q.property active)
      change raw (unitLift q.val) x-m*raw (unitLift y) x=0 at active
      nlinarith only [up,congrArg (fun r : ℝ => V 3*r) active]
  letI : Fintype A := fin.fintype
  obtain ⟨z,hz⟩ := strict_step test x (tangent V x) weak inc
  have zk : z∈K := fun i => (neg_pos.mp (hz (Sum.inl i))).le
  have larger : m<H z := (Finset.lt_inf'_iff tn).mpr (fun q hq => (lt_div_iff₀ (pos y zk)).mpr
    (sub_pos.mp (hz (Sum.inr (⟨q,fin.mem_toFinset.mp hq⟩ : A)))))
  exact larger.not_ge (maximal zk)

/-- An interior target is in an actual nearest-site hull with a
strictly interior observer. All active native facet constraints are
dealt with at once, including nonsimple corners. -/
theorem interior_dual_cover {a : Point} (base : Vertex C a) {y : Point}
    (target : ∀ i, affineRow (C.rows i) (flat y)<0) :
    ∃ p : Point, (∀ i, affineRow (C.rows i) (flat p)<0) ∧ flat y∈dualBlock (physicalSites C a) p := by
  classical
  let A := physicalSites C a
  have fin : A.Finite := physical_finite C a
  have ne : A.Nonempty := ⟨a,signAt C a,⟨_,actual_chamber C base⟩,actual_site C base base⟩
  obtain ⟨p,hp,m,mp,cannot⟩ := optimal_observer C fin ne y
  let J := {i : I // affineRow (C.rows i) (flat p)=0}
  let N := Submodule.span ℝ (Set.range (fun i : J => dualRow (C.rows i.val)))
  have orth {z : Point} (hz : ∀ i : J, affineRow (C.rows i.val) (flat z)=0) :
      ∀ v∈N, lor v (unitLift z)=0 := by
    have sub : N≤LinearMap.ker (lor (unitLift z)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change lor (unitLift z) (dualRow (C.rows i.val))=0
      rw [lor_comm,dual_eval]
      have eq := hz i
      rw [row_at,mul_eq_zero] at eq
      exact eq.resolve_right (radius_pos _).ne'
    intro v hv
    rw [lor_comm]
    exact sub hv
  have strict (i) : affineRow (C.rows i) (flat p)<0 := by
    apply (hp i).lt_of_ne
    intro active
    obtain ⟨V,mem,vals,sign⟩ := normal_projection N p (orth (fun j => j.property)) (unitLift y)
    have contains (j : J) : dualRow (C.rows j.val)∈N := Submodule.subset_span ⟨j,rfl⟩
    have inward (j : I) (active : affineRow (C.rows j) (flat p)=0) : evalRow (C.rows j) V<0 := by
      have val := vals _ (contains ⟨j,active⟩)
      rw [dual_eval,dual_eval] at val
      rw [val]
      have h := target j
      rw [row_at] at h
      exact neg_of_mul_neg_left h (radius_pos _).le
    have non : V≠0 := by intro e; have h := inward i active; rw [e,map_zero] at h; exact (lt_irrefl _) h
    apply cannot V inward
    intro q hq
    have vanish := orth (z:=q) (fun j => (shell_on_facet C base (show p∈facets C.rows j.val from ⟨hp,j.property⟩) hq).2) V mem
    rw [vanish,zero_sub]; exact neg_pos.mpr (mul_neg_of_pos_of_neg mp (sign non))
  refine ⟨p,strict,?_⟩
  by_contra missing
  obtain ⟨V,zero,positive⟩ := separate_shell (fin.subset (fun _ h => h.1)) y missing
  apply cannot V (fun i hi => ((strict i).ne hi).elim)
  intro q hq
  rw [zero,mul_zero,sub_zero]; exact positive q hq

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.optimal_observer
#print axioms SquareHex.NativeSites.interior_dual_cover
