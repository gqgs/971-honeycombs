import NativeKleinNearestRecovery
import GeometricMotionFaces
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Extreme

namespace SquareHex.KleinNearest
open Set Census.Geometry Census.Geometry.Orientation
noncomputable section

def body (A : Set Point) : Set Point := flat ⁻¹' convexHull ℝ (flat '' A)

private def axis (n : V) : Triple →ₗ[ℝ] ℝ where
  toFun := fun x=>n.dot (vec x)
  map_add' := by intros; simp [vec,V.dot];ring
  map_smul' := by intros; simp [vec,V.dot];ring

/-- Intrinsic hull membership can be tested at the point under inspection:
every direction has a listed site at least as far along that direction. -/
theorem body_iff_directions {A : Set Point} (finite : A.Finite) (x : Point) :
    x ∈ body A ↔ ∀ n : V, ∃ a∈A, n.dot x.val ≤ n.dot a.val := by
  constructor
  · intro h n
    by_contra! off
    have sub : flat '' A ⊆ (axis n) ⁻¹' Iio (n.dot x.val) := by
      rintro _ ⟨a,ha,rfl⟩;exact off a ha
    exact (lt_irrefl (n.dot x.val)) (show n.dot x.val < n.dot x.val from convexHull_min sub ((convex_Iio _).linear_preimage _) h)
  · intro valid
    by_contra outside
    obtain ⟨f,r,left,right⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      ((finite.image flat).isCompact_convexHull.isClosed) outside
    let n : V := ⟨f (1,0,0),f (0,1,0),f (0,0,1)⟩
    have linear (p : Point) : f (flat p)=n.dot p.val := by
      have dec : flat p=p.val.x • (1,0,0)+p.val.y • (0,1,0)+p.val.z • (0,0,1) := by
        ext <;> simp [flat,xyz]
      rw [dec,map_add,map_add,map_smul,map_smul,map_smul]
      simp [n,V.dot,mul_comm]
    obtain ⟨a,ha,h⟩:=valid n
    have lt := (left _ (subset_convexHull ℝ _ (mem_image_of_mem flat ha))).trans right
    rw [linear,linear] at lt
    exact lt.not_ge h

private theorem push_body (g : Motion) {A : Set Point} (fin : A.Finite) {p : Point} (hp : p∈body A) :
    g.toEquiv p∈body (g.toEquiv '' A) := by
  apply (body_iff_directions (fin.image _) _).mpr
  intro n
  obtain ⟨m,c,weak,on⟩:=MetricHalfspace.affine_transport g.inv n (g.toEquiv p)
  have atP : m.dot p.val=c := by
    simpa only [Motion.inv,Equiv.symm_apply_apply] using (on (g.toEquiv p)).mp rfl
  obtain ⟨a,ha,bound⟩:=(body_iff_directions fin p).mp hp m
  refine ⟨g.toEquiv a, mem_image_of_mem _ ha,?_⟩
  by_contra! lt
  have weakA := (weak (g.toEquiv a)).mp lt.le
  have neA := (on (g.toEquiv a)).not.mp lt.ne
  simp only [Motion.inv,Equiv.symm_apply_apply] at weakA neA
  exact (lt_of_le_of_ne weakA neA).not_ge (atP ▸ bound)

theorem body_image (g : Motion) {A : Set Point} (fin : A.Finite) :
    g.toEquiv '' body A=body (g.toEquiv '' A) := by
  ext y;constructor
  · rintro ⟨p,hit,rfl⟩;exact push_body g fin hit
  · intro hit
    refine ⟨g.toEquiv.symm y,?_,g.toEquiv.apply_symm_apply y⟩
    simpa only [Motion.inv,Equiv.symm_image_image] using push_body g.inv (fin.image _) hit

theorem maximal_image (g : Motion) (S : Set Point) :
    (fun A : Set Point => g.toEquiv '' A) '' maximalNearest S = maximalNearest (g.toEquiv '' S) := by
  have forward (f : Motion) {A P : Set Point} (h : A∈maximalNearest P) :
      f.toEquiv '' A∈maximalNearest (f.toEquiv '' P) := by
    obtain ⟨⟨c,rfl⟩,large⟩:=h
    refine ⟨⟨f.toEquiv c,move_nearest ..⟩,?_⟩
    intro d incl
    obtain ⟨e,rfl⟩:=f.toEquiv.surjective d
    rw [←move_nearest] at incl ⊢
    exact image_mono (large _ ((image_subset_image_iff f.toEquiv.injective).mp incl))
  ext A;constructor
  · rintro ⟨_,h,rfl⟩;exact forward g h
  · intro h
    refine ⟨g.toEquiv.symm '' A,?_,g.toEquiv.image_symm_image A⟩
    simpa only [Motion.inv,Equiv.symm_image_image] using forward g.inv h

/-- For any two qualifying subdivisions the specified bare-site motion
transports the entire families of unlabelled convex hulls. -/
theorem native_body_transport {I J : Type*} {S T : Set Point} (g : Motion)
    (moves : g.toEquiv '' S=T) (fin : S.Finite) (ne : S.Nonempty)
    (c : I → Point) (d : J → Point)
    (fullS : ∀ i,(interior (convexHull ℝ (flat '' nearest S (c i)))).Nonempty)
    (coverS : convexHull ℝ (flat '' S) ⊆ ⋃ i,convexHull ℝ (flat '' nearest S (c i)))
    (fullT : ∀ j,(interior (convexHull ℝ (flat '' nearest T (d j)))).Nonempty)
    (coverT : convexHull ℝ (flat '' T) ⊆ ⋃ j,convexHull ℝ (flat '' nearest T (d j))) :
    (fun A : Set Point=>g.toEquiv '' A) '' range (fun i=>body (nearest S (c i))) =
      range (fun j=>body (nearest T (d j))) := by
  subst T
  have src:=native_vertex_sets fin ne c fullS coverS
  have dst:=native_vertex_sets (fin.image _) (ne.image _) d fullT coverT
  have eqs := maximal_image g S
  rw [←src,←dst] at eqs
  ext B;constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    obtain ⟨j,hj⟩:=eqs ▸ mem_image_of_mem (fun A : Set Point=>g.toEquiv '' A)
      (mem_range_self (f:=fun i=>nearest S (c i)) i)
    exact ⟨j,(congrArg body hj).trans (body_image g (fin.subset (fun _ (h : _∈nearest S (c i))=>h.1))).symm⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨_,⟨i,rfl⟩,hi⟩:=eqs.symm ▸ mem_range_self (f:=fun j=>nearest (g.toEquiv '' S) (d j)) j
    exact ⟨_,⟨i,rfl⟩,(body_image g (fin.subset (fun _ (h : _∈nearest S (c i))=>h.1))).trans (congrArg body hi)⟩

end
end SquareHex.KleinNearest
#print axioms SquareHex.KleinNearest.body_iff_directions
#print axioms SquareHex.KleinNearest.body_image
#print axioms SquareHex.KleinNearest.maximal_image
#print axioms SquareHex.KleinNearest.native_body_transport
