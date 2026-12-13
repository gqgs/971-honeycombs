import MixedIntrinsicVertices
import MixedInternal0
import MixedInternal1
import MixedInternal2
import MixedInternal3

/-! The complete unordered ranked-flag set is intrinsic to the
unordered placed cube/prism bodies. No flag bijection, chosen images
of vertices or extension of a rooted frame is required. -/
namespace SquareHex.MixedMoves.Internal
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation
open SquareHex.NativeSites SquareHex.RootCodes FreeInventory.Variable.Polygon KleinFans Marked
noncomputable section

private theorem supplies (t : I4) : ∃ n,∃ T : Bank n,T.start=t ∧ Checked T := by
  fin_cases t
  · exact ⟨_,MixedInternal0.bank,rfl,MixedInternal0.checked⟩
  · exact ⟨_,MixedInternal1.bank,rfl,MixedInternal1.checked⟩
  · exact ⟨_,MixedInternal2.bank,rfl,MixedInternal2.checked⟩
  · exact ⟨_,MixedInternal3.bank,rfl,MixedInternal3.checked⟩

variable {S U : Type*} {b : Bool} {V : Table S} {Y : Table U} {s : S} {u : U}
    {ok : Valid b V} {oy : Valid b Y}

theorem all_frames (x : FlagLabel V s ok) (f : FrameCode)
    (mem : ∀ i,f.points i∈modelVertices (shape (V.tag x.val.1)))
    (metric : metricFits (shape (V.tag x.val.1)) f) :
    ∃ y : FlagLabel V s ok,Fits (shape (V.tag x.val.1)) x.val.2 f y := by
  obtain ⟨_,T,rt,cert⟩ := supplies (V.tag x.val.1)
  simpa only [rt] using realize cert x rt.symm f (by simpa only [rt] using mem) (by simpa only [rt] using metric)

private theorem site_to_corner (g : Motion) (x : FlagLabel V s ok) (y : FlagLabel Y u oy)
    (tag : V.tag x.val.1=Y.tag y.val.1) (points : ∀ i,g.toEquiv (placedSite x i)=placedSite y i) :
    cornerMatch g x y := by
  let k : GroupOfMotions := ⟨g.toEquiv,g.metric⟩
  have eq := motion_ext b (V.tag x.val.1) (representation.motion (k*x.val.2)) (representation.motion y.val.2) (fun i=>by
    simpa only [placedSite,representation,k,←tag] using congrArg unitLift (points i))
  intro j
  change (representation.motion (k*x.val.2)).toEquiv (sourcePoint b (V.tag x.val.1) j)=_
  rw [eq,tag]; rfl

private theorem site_mem (x : FlagLabel V s ok) (j : I4) : placedSite x j∈modeledSites x := by
  have legal : ∀ t i,siteCode t i∈modelVertices (shape t) := by decide
  exact ⟨_,mem_range_self (⟨_,legal (V.tag x.val.1) j⟩ : ModelIndex (shape (V.tag x.val.1))),rfl⟩

/-- Finding only the target body of an arbitrary flag suffices to find
the full physical flag with its correct short tag. -/
theorem match_in_body (g : Motion) (x : FlagLabel V s ok) (y : FlagLabel Y u oy)
    (body : g.toEquiv '' modeledBody x=modeledBody y) :
    ∃ z : FlagLabel Y u oy,V.tag x.val.1=Y.tag z.val.1 ∧ cornerMatch g x z := by
  let k := shape (Y.tag y.val.1)
  let a := representation.motion y.val.2
  have locate (i : I4) : ∃ v : ModelIndex k,g.toEquiv (placedSite x i)=a.toEquiv (prototypePoint k (length b) v) := by
    have hy := body_to_sites g x ((model_points_finite ..).image _) body _ (site_mem x i)
    obtain ⟨_,⟨v,rfl⟩,eq⟩ := hy
    exact ⟨v,eq.symm⟩
  let hits (i) := (locate i).choose
  have whereAt (i) := (locate i).choose_spec
  let f : FrameCode := ⟨V.tag x.val.1,fun i=>(hits i).val⟩
  have metric : metricFits k f := by
    intro i j
    have gramEq : pairing (site b (V.tag x.val.1) i) (site b (V.tag x.val.1) j)=
        pairing (prototypePoint k (length b) (hits i)) (prototypePoint k (length b) (hits j)) := by
      calc
        _ = pairing (g.toEquiv (placedSite x i)) (g.toEquiv (placedSite x j)) := by simp only [placedSite,pairing_motion]
        _ = _ := by rw [whereAt i,whereAt j,pairing_motion]
    unfold site at gramEq
    rw [prototype_metric (edge_positive b),prototype_metric (edge_positive b)] at gramEq
    have scale : (length b-1)/8≠0 := ne_of_gt (div_pos (sub_pos.mpr (edge_positive b)) (by norm_num))
    have z := mul_left_cancel₀ scale (add_left_cancel gramEq)
    exact_mod_cast z.symm
  obtain ⟨z,fit⟩ := all_frames y f (fun i=>(hits i).property) metric
  refine ⟨z,fit.1.symm,site_to_corner g x z fit.1.symm ?_⟩
  intro i
  apply inject_lift
  rw [fit.2 i,whereAt i,←motion_lift,←Material.lifted]

def modelFamily (V : Table S) (s : S) (ok : Valid b V) := range (fun x : FlagLabel V s ok=>modeledBody x)

theorem cloud_of_bodies (g : Motion)
    (bodies : (fun A : Set Point=>g.toEquiv '' A) '' modelFamily V s ok=modelFamily Y u oy) :
    moveFlag g '' flagCloud V s ok=flagCloud Y u oy := by
  ext p
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    have h := mem_image_of_mem (fun A : Set Point=>g.toEquiv '' A)
      (show modeledBody x∈modelFamily V s ok from mem_range_self x)
    rw [bodies] at h
    obtain ⟨y,eq⟩ := h
    obtain ⟨z,tag,c⟩ := match_in_body g x y eq.symm
    exact ⟨z,Prod.ext tag.symm (funext fun j=>(c j).symm)⟩
  · rintro ⟨y,rfl⟩
    have h : modeledBody y∈modelFamily Y u oy := mem_range_self y
    rw [←bodies] at h
    obtain ⟨_,⟨x,rfl⟩,eq⟩ := h
    have rev : g.inv.toEquiv '' modeledBody y=modeledBody x := by
      change g.toEquiv.symm '' modeledBody y=_
      rw [←eq,Equiv.symm_image_image]
    obtain ⟨z,tag,c⟩ := match_in_body g.inv y x rev
    refine ⟨_,mem_range_self z,Prod.ext tag.symm (funext fun j=>?_)⟩
    exact (g.toEquiv.apply_eq_iff_eq_symm_apply).mpr (c j).symm

end
end SquareHex.MixedMoves.Internal
#print axioms SquareHex.MixedMoves.Internal.all_frames
#print axioms SquareHex.MixedMoves.Internal.match_in_body
#print axioms SquareHex.MixedMoves.Internal.cloud_of_bodies
