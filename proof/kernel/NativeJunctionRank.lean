import NativeRootStrings

/-! A full-dimensional recovered block has a rank-three intrinsic
mirror system. This derives the rank from its physical hull. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

private def hChart : Triple →ᵃ[ℝ] R4 where
  toFun x := hom (vec x)
  linear := {
    toFun := fun x => four x.1 x.2.1 x.2.2 0
    map_add' := by intro x y; funext i; fin_cases i <;> simp [four]
    map_smul' := by intro c x; funext i; fin_cases i <;> simp [four] }
  map_vadd' := by intro x y; funext i; fin_cases i <;> simp [hom,vec,four]

theorem full_lifts_span {S : Set Point} (full : (interior (convexHull ℝ (flat '' S))).Nonempty) :
    Submodule.span ℝ (unitLift '' S)=⊤ := by
  let K := Submodule.span ℝ (unitLift '' S)
  let A := K.toAffineSubspace.comap hChart
  have incl : flat '' S ⊆ A := by
    rintro _ ⟨q,h,rfl⟩
    change hom q.val∈K
    have eq : hom q.val=radius q • unitLift q := by
      funext j; simp [unitLift,Pi.smul_apply,smul_eq_mul]; field_simp [(radius_pos q).ne']
    exact eq ▸ K.smul_mem _ (Submodule.subset_span ⟨q,h,rfl⟩)
  have all := affineSpan_le.mpr incl
  rw [affineSpan_eq_top_of_nonempty_interior full] at all
  have each (x : Triple) : hChart x∈K := all (show x∈(⊤ : AffineSubspace ℝ Triple) from trivial)
  apply top_unique
  intro z _
  have eq : z=hChart (z 0,z 1,z 2)+(z 3-1) • hChart 0 := by
    funext i; fin_cases i <;> simp [hChart,hom,vec,four]
  exact eq ▸ K.add_mem (each _) (K.smul_mem _ (each _))

variable {I : Type*} [Finite I] (C : CellData I)
local instance : Fintype (Walls C) := Fintype.ofFinite _

def rootSpan (p : Point) := Submodule.span ℝ (rootsAt C p)
def tangentSpace (p : Point) := LinearMap.ker (lor (unitLift p))

theorem tangent_rank (p : Point) : Module.finrank ℝ (tangentSpace p)=3 := by
  have n : lor (unitLift p)≠0 := by
    intro h
    have e : lor (unitLift p) (unitLift p)=1 := (lift_pair _ _).trans (pair_self _)
    rw [h] at e; norm_num at e
  have d := Module.Dual.finrank_ker_add_one_of_ne_zero n
  change Module.finrank ℝ (tangentSpace p)+1=Module.finrank ℝ (Fin 4 → ℝ) at d
  simp at d
  omega

omit [Finite I] in
theorem roots_tangent (p : Point) : rootSpan C p≤tangentSpace p := by
  apply Submodule.span_le.mpr
  intro d h
  exact (lor_comm _ _).trans h.2

theorem nearest_difference {a p q v : Point} (base : Vertex C a) (inside : flat p∈nativeBody C)
    (nearQ : q∈nearestSet (physicalSites C a) p) (nearV : v∈nearestSet (physicalSites C a) p) :
    unitLift q-unitLift v∈rootSpan C p := by
  classical
  obtain ⟨s,hs,eq⟩ := nearQ.1
  obtain ⟨t,ht,ev⟩ := nearV.1
  have weak {r} (ok : (chamber C r).Nonempty) {w} (id : chamberSite C a r=unitLift w)
      (near : w∈nearestSet (physicalSites C a) p) : ∀ j, 0≤SquareHex.Zone.oriented (r j) (wallForm C j) (flat p) := by
    have h := (metric_incident C base inside ok id).2 near
    change flat p∈closure (SquareHex.Zone.positive (nativeBody C) _) at h
    rw [SquareHex.Zone.chamber_closure (P:=nativeBody C) C.compact.isClosed (nativeConvex C) _ ok] at h
    exact h.2
  rw [←eq,←ev]
  unfold chamberSite SquareHex.Zone.site
  rw [add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro w _
  by_cases same : s w=t w
  · rw [same,sub_self]; exact Submodule.zero_mem _
  have n := weak hs eq nearQ w
  have m := weak ht ev nearV w
  have z : wallForm C w (flat p)=0 := by
    cases h : s w <;> cases k : t w <;> simp [SquareHex.Zone.oriented,h,k] at n m same <;> linarith
  rw [wall_measure,neg_eq_zero,mul_eq_zero] at z
  have root : normal C w∈rootsAt C p := ⟨⟨w,Or.inl rfl⟩,z.resolve_right (radius_pos _).ne'⟩
  have mem := (rootSpan C p).smul_mem (1/2 : ℝ) (Submodule.subset_span root)
  exact (rootSpan C p).sub_mem ((rootSpan C p).smul_mem _ mem) ((rootSpan C p).smul_mem _ mem)

/-- Full physical block dimension forces its roots to span the entire
spacelike tangent three-plane, even at an arbitrarily multiple junction. -/
theorem full_root_span {a p : Point} (base : Vertex C a) (inside : flat p∈nativeBody C)
    (full : (interior (dualBlock (physicalSites C a) p)).Nonempty) :
    rootSpan C p=tangentSpace p := by
  classical
  let N := rootSpan C p
  let S := nearestSet (physicalSites C a) p
  have span := full_lifts_span full
  obtain ⟨s,hs,hp⟩ := chamber_cover C base inside
  obtain ⟨v,ev⟩ := native_future_unit C base hs
  have hv := (metric_incident C base inside hs ev).mp hp
  let T := Submodule.span ℝ ({unitLift v} : Set R4)
  have all : N⊔T=⊤ := by
    apply top_unique
    rw [←span]
    apply Submodule.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    have diff := nearest_difference C base inside hq hv
    exact sub_add_cancel (unitLift q) (unitLift v) ▸
      (N⊔T).add_mem (show unitLift q-unitLift v∈N⊔T from (le_sup_left : N≤N⊔T) diff)
        (show unitLift v∈N⊔T from (le_sup_right : T≤N⊔T) (Submodule.subset_span (mem_singleton _)))
  have dims := N.finrank_sup_add_finrank_inf_eq T
  rw [all,finrank_top] at dims
  have lift_ne : unitLift v≠0 := by
    have t : lor (unitLift v) (unitLift v)=1 := (lift_pair _ _).trans (pair_self _)
    intro h; rw [h,map_zero] at t; norm_num at t
  have dT : Module.finrank ℝ T=1 := finrank_span_singleton lift_ne
  rw [dT] at dims
  change Module.finrank ℝ (Fin 4 → ℝ)+_=Module.finrank ℝ N+1 at dims
  simp at dims
  apply Submodule.eq_of_le_of_finrank_le (roots_tangent C p)
  rw [tangent_rank]
  change 3≤Module.finrank ℝ N
  omega

/-- Three genuine active roots can be chosen as a basis of the full tangent
space, solely from full dimension of the physical block. -/
theorem full_root_basis {a p : Point} (base : Vertex C a) (inside : flat p∈nativeBody C)
    (full : (interior (dualBlock (physicalSites C a) p)).Nonempty) :
    ∃ r : Fin 3 → R4, (∀ i, r i∈rootsAt C p) ∧ LinearIndependent ℝ r ∧
      Submodule.span ℝ (Set.range r)=tangentSpace p := by
  classical
  obtain ⟨b,bs,eq,li⟩ := exists_linearIndependent ℝ (rootsAt C p)
  letI := (LinearIndependent.set_finite_of_isNoetherian li).fintype
  have rangeEq : Set.range ((↑) : b → R4)=b := Subtype.range_coe
  have dim := finrank_span_eq_card li
  rw [rangeEq,eq,←show rootSpan C p=Submodule.span ℝ (rootsAt C p) from rfl,
    full_root_span C base inside full,tangent_rank] at dim
  let e : Fin 3 ≃ b := (Fintype.equivFinOfCardEq dim.symm).symm
  let r (i : Fin 3) : R4 := (e i).val
  have rangeR : Set.range r=b := by
    ext x; constructor
    · rintro ⟨i,rfl⟩; exact (e i).property
    · intro hx; exact ⟨e.symm ⟨x,hx⟩,by simp [r]⟩
  refine ⟨r,fun i => bs (e i).property,li.comp e e.injective,?_⟩
  rw [rangeR,eq]; exact full_root_span C base inside full

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.full_lifts_span
#print axioms SquareHex.NativeSites.nearest_difference
#print axioms SquareHex.NativeSites.full_root_span
#print axioms SquareHex.NativeSites.full_root_basis
