import NativeDualBlocks

/-! The physical dual construction respects the native face lattice:
every nearest site lies on every facet containing its observer. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section
variable {I : Type*} [Finite I] (C : CellData I)
local instance : Fintype (Walls C) := Fintype.ofFinite _

omit [Finite I] in
private theorem weak_at {s} (ok : (chamber C s).Nonempty) {p : Point} (close : flat p∈closure (chamber C s)) (w) :
    0≤SquareHex.Zone.oriented (s w) (wallForm C w) (flat p) := by
  change flat p∈closure (SquareHex.Zone.positive (nativeBody C) _) at close
  rw [SquareHex.Zone.chamber_closure (P:=nativeBody C) C.compact.isClosed (nativeConvex C) _ ok] at close
  exact close.2 w

theorem facet_shell_nonempty {p : Point} {i : I} (hp : p∈facets C.rows i) :
    ∃ v : Point, Vertex C v ∧ v∈facets C.rows i ∧ flat p∈closure (chamber C (signAt C v)) := by
  classical
  obtain ⟨f,P,k,face⟩ := C.regular i
  let z : Fin (order f) := ⟨0,by rcases k with rfl|rfl <;> decide⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun t => pairing p (P.point t)) ⟨z,Finset.mem_univ _⟩
  let v := P.point j
  have hv : v∈P.vertices := ⟨j,rfl⟩
  have b : Vertex C v := ⟨i,f,P,face,hv⟩
  refine ⟨v,b,face ▸ hull_contains _ hv,?_⟩
  change flat p∈closure (SquareHex.Zone.positive (nativeBody C) _)
  rw [SquareHex.Zone.chamber_closure (P:=nativeBody C) C.compact.isClosed (nativeConvex C) _
    ⟨flat v,actual_chamber C b⟩]
  refine ⟨hp.1,?_⟩
  intro w
  have h := facet_nearest_sign C w P face (face.symm ▸ hp) hv (by rintro y ⟨l,rfl⟩; exact hj l (Finset.mem_univ _))
  have strict := (actual_chamber C b).2 w
  cases e : signAt C v w <;> simp [SquareHex.Zone.oriented,e,wall_measure] at strict ⊢
  · exact mul_nonneg (by
      by_contra! neg
      exact (mul_neg_of_neg_of_pos neg (pos_of_mul_pos_left strict (radius_pos _).le)).not_ge h) (radius_pos _).le
  · exact mul_nonpos_of_nonpos_of_nonneg (by
      by_contra! pos
      exact (mul_neg_of_pos_of_neg pos (neg_of_mul_neg_left strict (radius_pos _).le)).not_ge h) (radius_pos _).le

/-- The equality is for the physical facet itself, including observers
on a native edge or vertex with several simultaneous active rows. -/
theorem shell_on_facet {a p q : Point} (base : Vertex C a) {i : I} (hp : p∈facets C.rows i)
    (near : q∈nearestSet (physicalSites C a) p) : q∈facets C.rows i := by
  obtain ⟨v,b,hv,touch⟩ := facet_shell_nonempty C hp
  obtain ⟨s,ok,lift⟩ := near.1
  have close := (metric_incident C base hp.1 ok lift).2 near
  have obs := actual_site C base b
  let l := evalRow (C.rows i)
  have term (w) : l ((if s w then (1:ℝ) else -1) • halfNormal C w) =
      l ((if signAt C v w then (1:ℝ) else -1) • halfNormal C w) := by
    by_cases same : s w = signAt C v w
    · rw [same]
    · have u := weak_at C ok close w
      have z := weak_at C ⟨_,actual_chamber C b⟩ touch w
      have vanish : wallForm C w (flat p)=0 := by
        cases e : s w <;> cases g : signAt C v w <;> simp [SquareHex.Zone.oriented,e,g] at u z same <;> linarith
      rw [wall_measure,neg_eq_zero,mul_eq_zero] at vanish
      have n := common_facet_pole C w hp (vanish.resolve_right (radius_pos _).ne')
      simp only [map_smul,halfNormal,l,n,smul_zero]
  have equal : l (unitLift q) = l (unitLift v) := by
    rw [←lift,←obs]
    unfold chamberSite SquareHex.Zone.site
    rw [map_add,map_add,map_sum,map_sum,Finset.sum_congr rfl (fun w _ => term w)]
  have out := hv.2
  rw [row_at,mul_eq_zero] at out
  refine ⟨(native_site_in_chamber C base ok lift).1,?_⟩
  rw [row_at]
  change l (unitLift q)*radius q=0
  rw [equal,show l (unitLift v)=0 from out.resolve_right (radius_pos _).ne',zero_mul]

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.facet_shell_nonempty
#print axioms SquareHex.NativeSites.shell_on_facet
