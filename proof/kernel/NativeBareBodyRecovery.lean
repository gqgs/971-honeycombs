import NativeKleinNearestTransport

namespace SquareHex.KleinNearest
open Set Census.Geometry Census.Geometry.Orientation
noncomputable section

/-- Corners belong to the bare Klein body itself. -/
def corners (K : Set Point) : Set Point :=
  {p | flat p ∈ (flat '' K).extremePoints ℝ}

private theorem segment_move (g : Motion) {p a b : Point}
    (h : flat p ∈ segment ℝ (flat a) (flat b)) :
    flat (g.toEquiv p) ∈ segment ℝ (flat (g.toEquiv a)) (flat (g.toEquiv b)) := by
  have src : p∈body {a,b} := by simpa [body,image_pair,convexHull_pair] using h
  have dst : g.toEquiv p∈body (g.toEquiv '' {a,b}) :=
    body_image g ((finite_singleton b).insert a) ▸ mem_image_of_mem g.toEquiv src
  simpa [body,image_pair,convexHull_pair] using dst

private theorem corners_forward (g : Motion) {K : Set Point} {p : Point} (hp : p∈corners K) :
    g.toEquiv p ∈ corners (g.toEquiv '' K) := by
  obtain ⟨mem,ends⟩ := mem_extremePoints_iff_forall_segment.mp hp
  obtain ⟨p',hp',same⟩:=mem
  obtain rfl:=flat_inj same
  apply mem_extremePoints_iff_forall_segment.mpr
  refine ⟨mem_image_of_mem _ (mem_image_of_mem _ hp'),?_⟩
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩ _ ⟨_,⟨b,hb,rfl⟩,rfl⟩ seg
  have old : flat p' ∈ segment ℝ (flat a) (flat b) := by
    simpa only [Motion.inv,Equiv.symm_apply_apply] using segment_move g.inv seg
  exact (ends _ (mem_image_of_mem flat ha) _ (mem_image_of_mem flat hb) old).imp
    (fun e=>congrArg (fun z=>flat (g.toEquiv z)) (flat_inj e))
    (fun e=>congrArg (fun z=>flat (g.toEquiv z)) (flat_inj e))

theorem corners_image (g : Motion) (K : Set Point) :
    g.toEquiv '' corners K=corners (g.toEquiv '' K) := by
  ext z;constructor
  · rintro ⟨p,h,rfl⟩;exact corners_forward g h
  · intro h
    refine ⟨g.toEquiv.symm z,?_,g.toEquiv.apply_symm_apply z⟩
    simpa only [Motion.inv,Equiv.symm_image_image] using corners_forward g.inv h

/-- No atomic data enter the definition on the right-hand side. -/
def recovered (K : Set Point) : Set (Set Point) := body '' maximalNearest (corners K)

/-- A bare motion of the native cell carries its recovered atomic bodies. -/
theorem recovered_image (g : Motion) (K : Set Point) (fin : (corners K).Finite) :
    (fun B : Set Point=>g.toEquiv '' B) '' recovered K = recovered (g.toEquiv '' K) := by
  unfold recovered;rw [←corners_image,←maximal_image]
  ext B;constructor
  · rintro ⟨_,⟨A,h,rfl⟩,rfl⟩
    obtain ⟨c,ec⟩:=h.1
    subst A
    exact ⟨_,mem_image_of_mem _ h,(body_image g (fin.subset (fun _ (z : _∈nearest (corners K) c)=>z.1))).symm⟩
  · rintro ⟨_,⟨A,h,rfl⟩,rfl⟩
    obtain ⟨c,ec⟩:=h.1
    subst A
    exact ⟨_,mem_image_of_mem _ h,body_image g (fin.subset (fun _ (z : _∈nearest (corners K) c)=>z.1))⟩

/-- The cells specified by a covering and per-vertex circumsphere tests
are recovered from the bare body. Each true list must attain its radius.
All other native corners are strictly farther from the same center. -/
theorem recovered_of_tests {I : Type*} (K : Set Point) (A : I → Set Point)
    (c : I → Point) (r : I → ℝ) (finite : (corners K).Finite)
    (existsCorner : (corners K).Nonempty)
    (haveSite : ∀ i, (A i).Nonempty) (listed : ∀ i, A i ⊆ corners K)
    (onSphere : ∀ i x, x ∈ A i → pairing (c i) x = r i)
    (outside : ∀ i x, x ∈ corners K → x ∉ A i → r i < pairing (c i) x)
    (full : ∀ i, (interior (convexHull ℝ (flat '' A i))).Nonempty)
    (cover : convexHull ℝ (flat '' corners K) ⊆ ⋃ i, convexHull ℝ (flat '' A i)) :
    range (fun i=>body (A i))=recovered K := by
  have sets (i) : A i=nearest (corners K) (c i) := by
    ext x;constructor
    · intro hx
      refine ⟨listed i hx,fun y hy=>?_⟩
      rw [onSphere i _ hx]
      by_cases h : y∈A i
      · exact (onSphere i _ h).ge
      · exact (outside i y hy h).le
    · rintro ⟨hx,low⟩;by_contra no
      obtain ⟨v,hv⟩:=haveSite i
      exact (outside i x hx no).not_ge ((low _ (listed i hv)).trans_eq (onSphere i v hv))
  have fam := native_vertex_sets finite existsCorner c
    (by simpa only [←sets] using full) (by simpa only [←sets] using cover)
  unfold recovered
  rw [←fam,←range_comp]
  exact congrArg range (funext (fun i=>congrArg body (sets i)))

/-- Take the union of the recovered families over an arbitrary cell set.
Repeated group memberships contribute the same physical atom only once. -/
def allRecovered (N : Set (Set Point)) : Set (Set Point) := ⋃ K∈N,recovered K

theorem all_recovered_image (g : Motion) (N : Set (Set Point)) (fin : ∀ K∈N,(corners K).Finite) :
    (fun A : Set Point=>g.toEquiv '' A) '' allRecovered N =
      allRecovered ((fun K : Set Point=>g.toEquiv '' K) '' N) := by
  ext B;constructor
  · rintro ⟨A,ha,rfl⟩
    obtain ⟨K,hK,here⟩ := mem_iUnion₂.mp ha
    exact mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ hK,recovered_image g K (fin K hK) ▸
      mem_image_of_mem (fun A : Set Point=>g.toEquiv '' A) here⟩
  · intro hb
    obtain ⟨_,⟨K,hK,rfl⟩,here⟩ := mem_iUnion₂.mp hb
    obtain ⟨A,ha,rfl⟩ := (recovered_image g K (fin K hK)).symm ▸ here
    exact ⟨A,mem_iUnion₂.mpr ⟨K,hK,ha⟩,rfl⟩

end
end SquareHex.KleinNearest
#print axioms SquareHex.KleinNearest.corners_image
#print axioms SquareHex.KleinNearest.recovered_image
#print axioms SquareHex.KleinNearest.recovered_of_tests
#print axioms SquareHex.KleinNearest.all_recovered_image
