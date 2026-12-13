import MixedIntrinsicVertices

/-! In each measured flag the rank-three wall supports the full modeled
solid. The three internal flips preserve its complete unordered vertex set. -/
namespace SquareHex.MixedMoves.Internal
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation
open SquareHex.NativeSites SquareHex.RootCodes FreeInventory.Variable.Polygon KleinFans Marked Material Template
noncomputable section

def baryCoeffs (t : I4) (v : Vector3) : I4→ℤ :=
  let p := siteCode t 0
  let a := (v.1-p.1)/2
  let b := (v.2.1-p.2.1)/2
  let c := (v.2.2-p.2.2)/2
  if t<2 then ![1-a-b-c,a,b,c] else if t=2 then ![1-a-b-c,a,c,b] else ![1-a-b-c,c,a,b]

def mappedCoord (e : Fin 22) (v : Vector3) (j : I4) :=
  ∑ l,(∑ i,baryCoeffs (shortMove e).dst v i*zcoeff e i l)*homogeneous (siteCode (shortMove e).src l) j
def mappedVertex (e : Fin 22) (v : Vector3) : Vector3 := (mappedCoord e v 0,mappedCoord e v 1,mappedCoord e v 2)

private theorem decode : ∀ t,∀ v∈modelVertices (shape t),∀ j,
    ∑ i,baryCoeffs t v i*homogeneous (siteCode t i) j=homogeneous v j := by decide

private theorem signs : ∀ t,∀ v∈modelVertices (shape t),0≤∑ i,Panels.normals t 3 i*baryCoeffs t v i := by decide

private theorem vertex_action : ∀ e,(shortMove e).rank≠3 → ∀ v∈modelVertices (shape (shortMove e).dst),
    mappedVertex e v∈modelVertices (shape (shortMove e).src) ∧ ∀ j,mappedCoord e v j=homogeneous (mappedVertex e v) j := by
  intro e; fin_cases e <;> decide +revert

private theorem types : ∀ b e,((reads b e).src,(reads b e).rank,(reads b e).dst)=
    ((shortMove e).src,(shortMove e).rank,(shortMove e).dst) := by decide

private theorem linear_coords (k : Shape) (q : ℝ) (F : I4→Vector3) (v : Vector3) (c : I4→ℤ)
    (h : ∀ j,∑ i,c i*homogeneous (F i) j=homogeneous v j) :
    combine (fun i=>(c i:ℝ)) (fun i=>materialLift k q (F i))=materialLift k q v := by
  unfold materialLift
  unfold combine
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_smul]
  congr 1; exact_mod_cast h j

private theorem from_coords (b : Bool) (t : I4) (v : ModelIndex (shape t)) :
    unitLift (prototypePoint (shape t) (length b) v)=combine (fun i=>(baryCoeffs t v.val i:ℝ)) (frame b t) := by
  have points (i) : frame b t i=materialLift (shape t) (length b) (siteCode t i) := (Material.lifted _ _ ⟨_,_⟩).symm
  rw [←Material.lifted,show frame b t=(fun i=>materialLift (shape t) (length b) (siteCode t i)) from funext points]
  exact (linear_coords _ _ _ _ _ (decode t v.val v.property)).symm

private theorem send_vertex (b : Bool) (e : Fin 22) (inside : (shortMove e).rank≠3)
    (v : ModelIndex (shape (shortMove e).dst)) :
    ∃ w : ModelIndex (shape (shortMove e).src),(motion b e).toEquiv (prototypePoint _ (length b) v)=prototypePoint _ (length b) w := by
  have checked := vertex_action e inside v.val v.property
  refine ⟨⟨mappedVertex e v.val,checked.1⟩,?_⟩
  apply inject_lift
  rw [←motion_lift,from_coords]
  have src : (reads b e).src=(shortMove e).src := congrArg Prod.fst (types b e)
  have dst : (reads b e).dst=(shortMove e).dst := congrArg (fun p : I4×I4×I4=>p.2.2) (types b e)
  have cols (i) : motionLift (motion b e) (frame b (shortMove e).dst i)=moved b e i := by
    rw [←dst]; exact (motion_lift _ _).trans (motion_columns b e i)
  rw [←Material.lifted]
  have points (i) : frame b (shortMove e).src i=materialLift (shape (shortMove e).src) (length b) (siteCode (shortMove e).src i) := (Material.lifted _ _ ⟨_,_⟩).symm
  let c := fun l=>∑ i,baryCoeffs (shortMove e).dst v.val i*zcoeff e i l
  calc
    _ = combine (fun i=>(c i:ℝ)) (frame b (shortMove e).src) := by
      simp only [combine,map_sum,map_smul,cols,moved,internal_coeff b e inside,src,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.sum_smul]
      simp [c]
    _ = _ := by
      rw [show frame b (shortMove e).src=(fun i=>materialLift (shape (shortMove e).src) (length b) (siteCode (shortMove e).src i)) from funext points]
      exact linear_coords _ _ _ _ c checked.2

variable {S : Type*} {b : Bool} {V : Table S} {s : S} {ok : Valid b V}
private theorem sites_subset (x : FlagLabel V s ok) (r : I4) (ne : r≠3) :
    modeledSites ((registered b V s ok).cross x r)⊆modeledSites x := by
  let e := code b V x.val.1 r
  have valid := ok x.val.1 r
  have sr : (shortMove e).src=V.tag x.val.1 := (congrArg Prod.fst (types b e)).symm.trans valid.2.1
  have rk : (shortMove e).rank=r := (congrArg (fun p : I4×I4×I4=>p.2.1) (types b e)).symm.trans valid.2.2.1
  have ds : (shortMove e).dst=V.tag (V.next x.val.1 r) :=
    (congrArg (fun p : I4×I4×I4=>p.2.2) (types b e)).symm.trans valid.2.2.2.1
  have inner : ∀ z∈modelPoints b (V.tag (V.next x.val.1 r)),(motion b e).toEquiv z∈modelPoints b (V.tag x.val.1) := by
    rw [←ds,←sr]
    rintro _ ⟨v,rfl⟩
    obtain ⟨w,eq⟩ := send_vertex b e (rk ▸ ne) v
    exact ⟨w,eq.symm⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,inner z hz,rfl⟩

theorem sites_stay (x : FlagLabel V s ok) (r : I4) (ne : r≠3) :
    modeledSites ((registered b V s ok).cross x r)=modeledSites x := by
  refine Subset.antisymm (sites_subset x r ne) ?_
  have back := sites_subset ((registered b V s ok).cross x r) r ne
  have undo : (registered b V s ok).cross ((registered b V s ok).cross x r) r = x := (registered b V s ok).system.rank_back s r x
  rw [undo] at back
  exact back

theorem same_model {x y : FlagLabel V s ok} (joined : (registered b V s ok).residue 3 x y) :
    modeledBody y=modeledBody x := by
  apply congrArg pointHull
  induction joined with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨r,ne,rfl⟩ := edge
    exact (sites_stay _ r ne).trans ih

theorem supports_model (x : FlagLabel V s ok) {p : Point} (h : p∈modeledBody x) :
    0≤(atLabel x).form 3 (sectionMap (flat p)) := by
  let l := ((atLabel x).form 3).toAffineMap.comp sectionMap
  have sites : flat '' modeledSites x⊆l ⁻¹' Ici 0 := by
    rintro _ ⟨_,⟨_,⟨v,rfl⟩,rfl⟩,rfl⟩
    change 0≤(atLabel x).form 3 (sectionMap (flat ((representation.motion x.val.2).toEquiv (prototypePoint _ _ v))))
    rw [section_at,map_smul,←motion_lift]
    apply mul_nonneg (radius_pos _).le
    change 0≤Panels.wall b (V.tag x.val.1) 3 ((linearPlacement x.val.2).symm ((linearPlacement x.val.2) _))
    rw [LinearEquiv.symm_apply_apply,from_coords,Panels.evaluate]
    exact_mod_cast signs _ v.val v.property
  exact convexHull_min sites ((convex_Ici (0:ℝ)).affine_preimage l) h

end
end SquareHex.MixedMoves.Internal
#print axioms SquareHex.MixedMoves.Internal.sites_stay
#print axioms SquareHex.MixedMoves.Internal.same_model
#print axioms SquareHex.MixedMoves.Internal.supports_model
