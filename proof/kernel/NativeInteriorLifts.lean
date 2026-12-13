import NativeBoundaryCollar
import NativeExtremeChamber

/-! Exact future-unit normalization by a quadratic maximum argument.
All signs and timelike vectors use the release's physical Lorentz chart. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
open SquareHex.Sweep
noncomputable section

def physicalLift (z : R4) := ∃ q : Point, z=unitLift q

private theorem diag (z : R4) : lor z z=(z 3)^2-7*((z 0)^2+(z 1)^2+(z 2)^2) := by
  simp [lor,evalRow,linear,weight,Fin.sum_univ_four]; ring

/-- Every future unit Lorentz vector has an actual Klein point as its lift. -/
theorem of_time (z : R4) (unit : lor z z=1) (time : 0<z 3) : physicalLift z := by
  let v : V := ⟨z 0/z 3,z 1/z 3,z 2/z 3⟩
  have norm := (diag z).symm.trans unit
  have id : 1-7*v.dot v=(1/z 3)^2 := by
    dsimp [v,V.dot]
    field_simp [time.ne']
    nlinarith only [norm]
  have pos : 0<(1/z 3)^2 := by positivity
  let q : Point := ⟨v,by linarith only [id,pos]⟩
  have rad : radius q=1/z 3 := (sq_eq_sq₀ (radius_pos q).le (one_div_pos.mpr time).le).mp ((radius_sq q).trans id)
  refine ⟨q,?_⟩
  funext i
  fin_cases i <;> simp [unitLift,rad,q,v,hom,four,time.ne']

private theorem future_of_score {z : R4} (unit : lor z z=1) (p : Point)
    (score : 0<lor (unitLift p) z) : physicalLift z := by
  by_cases h : 0<z 3
  · exact of_time z unit h
  have timelike := (diag z).symm.trans unit
  have neg : z 3 < 0 := by
    apply lt_of_le_of_ne (not_lt.mp h)
    intro eq
    rw [eq] at timelike
    nlinarith only [timelike,sq_nonneg (z 0),sq_nonneg (z 1),sq_nonneg (z 2)]
  have nu : lor (-z) (-z)=1 := by rw [map_neg,lor_comm,map_neg,neg_neg,unit]
  obtain ⟨q,eq⟩ := of_time (-z) nu (neg_pos.mpr neg)
  have pos : 0 < lor (unitLift p) (unitLift q) := by
    change 0<Projective.form (unitLift p) (unitLift q)
    rw [lift_pair]; exact div_pos (ChamberNearest.Klein.mixedPositive p q) (mul_pos (radius_pos p) (radius_pos q))
  rw [←eq,map_neg] at pos
  linarith

private theorem polarize (o u : R4) :
    lor (o+u) (o+u) - lor (o-u) (o-u)=4*lor o u := by
  rw [map_add,map_sub,lor_comm (o+u) o,lor_comm (o+u) u,lor_comm (o-u) o,lor_comm (o-u) u,
    map_add,map_add,map_sub,map_sub,lor_comm u o]; ring

/-- For a finite three-dimensional affine arrangement, boundary
normalization determines the interior. The only Lorentz compatibility
required is that the active normals annihilate the point observer. -/
theorem interior_lifts {J : Type*} [Fintype J] {K : Set E} (compact : IsCompact K) (cv : Convex ℝ K)
    (f : J → E →ᵃ[ℝ] ℝ) (origin : R4) (n : J → R4)
    (observes : ∀ p ∈ interior K, ∃ o : Point, ∀ i, f i p=0 → lor (unitLift o) (n i)=0)
    (rim : ∀ s, (region K f s).Nonempty → ¬physicalLift (SquareHex.Zone.site origin 1 n s) →
      closure (region K f s) ⊆ interior K) {s} (feasible : (region K f s).Nonempty) :
    physicalLift (SquareHex.Zone.site origin 1 n s) := by
  classical
  let L := fun i => (f i).linear
  obtain ⟨F⟩ := frame_exists L
  let bad := fun a => ¬physicalLift (SquareHex.Zone.site origin 1 n a)
  by_contra fail
  obtain ⟨p,ip,d,rg,failed,upper⟩ := extreme compact cv f bad rim ⟨s,feasible,fail⟩ F.height F.rises
  let active := Finset.univ.filter (fun i => f i p=0)
  let O := origin + ∑ i ∈ Finset.univ.filter (fun i => f i p≠0), pol (f i p) • n i
  let U := fun e : E => ∑ i ∈ active, pol (L i e) • n i
  let Z := fun e => SquareHex.Zone.site origin 1 n (germ f p e)
  have split (e : E) : Z e=O+U e := by
    let g := fun i => (if germ f p e i then (1:ℝ) else -1) • n i
    have a (i) (hi : i ∈ active) : g i=pol (L i e) • n i := by
      have hz := (Finset.mem_filter.mp hi).2
      simp [g,germ,hz,L,pol]
    have b (i) (hi : i ∈ Finset.univ.filter (fun i => f i p≠0)) : g i=pol (f i p) • n i := by
      simp [g,germ,(Finset.mem_filter.mp hi).2,pol]
    change origin+∑ i,g i=_
    rw [←Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => f i p=0) g]
    change origin+((∑ i∈active,g i)+_)=_
    rw [Finset.sum_congr rfl a,Finset.sum_congr rfl b]
    dsimp [O,U]; abel
  have regN {e} (r : regularAt f p e) : regularAt f p (-e) := fun i hi => by simpa using r i hi
  have neg {e} (r : regularAt f p e) : U (-e)= -U e := by
    dsimp [U]; rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [map_neg,pol_neg (r i (Finset.mem_filter.mp hi).2),neg_smul]
  have upperGood (e) (r : regularAt f p e) (h : 0≤F.height e) : physicalLift (Z e) :=
    Classical.not_not.mp (upper e r h)
  have norm {z : R4} (zgood : physicalLift z) : lor z z=1 := by
    obtain ⟨q,rfl⟩ := zgood
    exact (lift_pair q q).trans (pair_self q)
  let coeff := fun i => lor O (n i)
  have projection (e) : lor O (U e)=∑ i∈active,pol (L i e)*coeff i := by
    simp [U,coeff,map_sum,smul_eq_mul]
  have samples (e) (he : F.height e=0) (off : ∀ i∈active, L i e≠0) :
      ∑ i∈active,pol (L i e)*coeff i=0 := by
    have r : regularAt f p e := fun i hi => off i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    have plus := norm (upperGood e r he.ge)
    have minus := norm (upperGood (-e) (regN r) (by rw [map_neg,he,neg_zero]))
    rw [split] at plus
    rw [split,neg r,←sub_eq_add_neg] at minus
    have eq := polarize O (U e)
    rw [plus,minus,projection] at eq
    linarith
  have live (i) (hi : i∈active) : L i≠0 := fun eq => rg i (Finset.mem_filter.mp hi).2 (by change L i d=0; rw [eq]; rfl)
  have zero := equator L F active coeff live samples d (fun i hi => rg i (Finset.mem_filter.mp hi).2)
  have down : F.height d<0 := lt_of_not_ge (fun ge => failed (upperGood d rg ge))
  have good := upperGood (-d) (regN rg) (by simpa using down.le)
  have minus := norm good
  rw [split,neg rg,←sub_eq_add_neg] at minus
  have eq := polarize O (U d)
  rw [minus,projection,zero,mul_zero,sub_eq_zero] at eq
  obtain ⟨o,seen⟩ := observes p ip
  have van : lor (unitLift o) (U d)=0 := by
    dsimp [U]; rw [map_sum]
    apply Finset.sum_eq_zero; intro i hi
    rw [map_smul,seen i (Finset.mem_filter.mp hi).2,smul_zero]
  obtain ⟨q,hq⟩ := good
  have pos : 0<lor (unitLift o) (unitLift q) := by
    change 0<Projective.form (unitLift o) (unitLift q)
    rw [lift_pair]; exact div_pos (ChamberNearest.Klein.mixedPositive o q) (mul_pos (radius_pos o) (radius_pos q))
  rw [←hq,split,neg rg,map_add,map_neg,van] at pos
  apply failed
  change physicalLift (Z d)
  rw [split]
  apply future_of_score eq o
  rw [map_add,van]; simpa using pos

variable {I : Type*} [Finite I] (C : CellData I)
local instance : Fintype (Walls C) := Fintype.ofFinite _

/-- Every feasible chamber of any physical native cell has a future-unit
Lorentz site. Only its measured native facets, common length and anchor
are inputs. The site may belong to a completely interior chamber. -/
theorem native_future_unit {anchor : Point} (a : Vertex C anchor) {s : Walls C → Bool}
    (feasible : (chamber C s).Nonempty) : ∃ q : Point, chamberSite C anchor s=unitLift q := by
  let K := poly (fun i => affineRow (C.rows i))
  have cv : Convex ℝ K := by
    have id : K=⋂ i, {x | affineRow (C.rows i) x ≤ 0} := by ext; simp [K,poly]
    exact id ▸ convex_iInter (fun i => (convex_Iic (0:ℝ)).affine_preimage (affineRow (C.rows i)))
  apply interior_lifts (K:=K) C.compact cv (wallForm C) (liftOrigin C anchor) (halfNormal C) _ _ feasible
  · intro p hp
    let o := kleinEquiv.symm ⟨p,C.inBall (interior_subset hp)⟩
    refine ⟨o,?_⟩
    intro w z
    change wallForm C w (flat o)=0 at z
    rw [wall_measure,neg_eq_zero,mul_eq_zero] at z
    rw [halfNormal,map_smul,lor_comm]
    simp [show lor (normal C w) (unitLift o)=0 from z.resolve_right (radius_pos _).ne']
  · intro sig ok bad p close
    have inside : p∈K := (closure_minimal (fun _ h => h.1) C.compact.isClosed) close
    have strict (i : I) : affineRow (C.rows i) p<0 := by
      apply (inside i).lt_of_ne
      intro eq
      let o := kleinEquiv.symm ⟨p,C.inBall inside⟩
      obtain ⟨v,_,_,lift⟩ := closure_boundary_site C a ok (show o∈facets C.rows i from ⟨inside,eq⟩) close
      exact bad ⟨v,lift⟩
    let U := ⋂ i, {x | affineRow (C.rows i) x<0}
    exact mem_interior.mpr ⟨U,fun z hz i => (mem_iInter.mp hz i).le,isOpen_iInter_of_finite
      (fun i => isOpen_lt (affineRow (C.rows i)).continuous_of_finiteDimensional continuous_const),
      mem_iInter.mpr strict⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.interior_lifts
#print axioms SquareHex.NativeSites.native_future_unit
