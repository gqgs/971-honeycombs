import MixedMaterialCenters

/-! The finite synchronized-state test acts on actual ranked Klein flags
and on all unions obtained by crossing declared erased facets. -/
namespace SquareHex.MixedMoves.Marked
open Census Census.Projective Census.Geometry Census.Geometry.Orientation Set
open FreeInventory.Variable.Polygon SquareHex.NativeSites KleinFans Template
noncomputable section

variable {S U : Type*} {V : Table S} {Y : Table U} {s : S} {u : U} {b : Bool}
    {ok : Valid b V} {oy : Valid b Y}

private def asElement (g : Motion) : GroupOfMotions := ⟨g.toEquiv,g.metric⟩

private theorem corner_spans (b : Bool) (t : I4) :
    Submodule.span ℝ (range (fun i=>unitLift (sourcePoint b t i)))=⊤ := by
  rw [←top_le_iff,←ray_spans b t]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨a,_,eq⟩ := source_scale b t i
  exact eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

private theorem fits_corners (g : Motion) (x : (registered b V s ok).Label) (y : (registered b Y u oy).Label)
    (tag : V.tag x.val.1=Y.tag y.val.1) :
    (∀ r,g.toEquiv (corner r x)=corner r y) ↔ asElement g*x.val.2=y.val.2 := by
  constructor
  · intro eq
    have lin : motionLift (representation.motion (asElement g*x.val.2))=motionLift (representation.motion y.val.2) := by
      apply LinearMap.ext_on_range (corner_spans b (V.tag x.val.1))
      intro i
      rw [motion_lift,motion_lift]
      simpa only [KleinFans.corner,representation,asElement,←tag] using congrArg unitLift (eq i)
    apply Subtype.ext; apply Equiv.ext
    intro p; apply inject_lift; exact (motion_lift (representation.motion (asElement g*x.val.2)) _).symm.trans
      ((DFunLike.congr_fun lin (unitLift p)).trans (motion_lift (representation.motion y.val.2) _))
  · intro eq r
    change (representation.motion (asElement g*x.val.2)).toEquiv (sourcePoint b (V.tag x.val.1) r)=_
    rw [eq,tag]; rfl

private theorem fits_sites (g : Motion) (x : (registered b V s ok).Label) (y : (registered b Y u oy).Label)
    (tag : V.tag x.val.1=Y.tag y.val.1) :
    (∀ i,g.toEquiv ((representation.motion x.val.2).toEquiv (site b (V.tag x.val.1) i))=
      (representation.motion y.val.2).toEquiv (site b (Y.tag y.val.1) i)) ↔ asElement g*x.val.2=y.val.2 := by
  constructor
  · intro h
    apply Subtype.ext
    apply motion_ext b (V.tag x.val.1) (representation.motion (asElement g*x.val.2)) (representation.motion y.val.2)
    intro i; exact congrArg unitLift (by simpa only [←tag] using h i)
  · intro eq i
    change (representation.motion (asElement g*x.val.2)).toEquiv _=_
    rw [eq,tag]

abbrev wordAt (V : Table S) (s : S) (ok : Valid b V) (w : List I4) :=
  SquareHex.Flag.walk (observations b V s ok (fun _=>())) (registered b V s ok).rootLabel w

theorem ignore_mark {M : Type*} (m : S→M) (x : (registered b V s ok).Label) (w : List I4) :
    SquareHex.Flag.walk (observations b V s ok m) x w=
    SquareHex.Flag.walk (observations b V s ok (fun _=>())) x w := by
  induction w generalizing x with
  | nil => rfl
  | cons r w ih => exact ih _

def rankAlignment {M : Type*} (g : Motion) (m : S→M) (n : U→M) (s : S) (u : U) (ok : Valid b V) (oy : Valid b Y) :=
  ∀ w, let x := wordAt V s ok w; let y := wordAt Y u oy w
    (V.tag x.val.1,m x.val.1)=(Y.tag y.val.1,n y.val.1) ∧ ∀ r,g.toEquiv (corner r x)=corner r y

theorem synchronized {M : Type*} [Fintype S] [Fintype U] (m : S→M) (n : U→M)
    (s : S) (u : U) (ok : Valid b V) (oy : Valid b Y) :
    (∃ pairs,shortChecks V Y m n s u pairs) ↔ ∃! g : Motion,rankAlignment g m n s u ok oy := by
  rw [short_ambient b V Y s u ok oy m n]
  apply existsUnique_congr
  intro g
  unfold SquareHex.Flag.word_alignment rankAlignment
  apply forall_congr'
  intro w
  rw [ignore_mark m,ignore_mark n]
  let x := wordAt V s ok w
  let y := wordAt Y u oy w
  change (_ ∧ _) ↔ ((V.tag x.val.1,m x.val.1)=(Y.tag y.val.1,n y.val.1) ∧ _)
  constructor
  · rintro ⟨e,maps⟩; refine ⟨e,?_⟩
    have tag := congrArg Prod.fst e
    exact (fits_corners g x y tag).mpr ((fits_sites g x y tag).mp maps)
  · rintro ⟨e,maps⟩; refine ⟨e,?_⟩
    have tag := congrArg Prod.fst e
    exact (fits_sites g x y tag).mpr ((fits_corners g x y tag).mp maps)

def allowed (V : Table S) (mark : S→Bool) (s : S) (ok : Valid b V) (start : List I4) : List I4→Prop
  | [] => True
  | r::rs => (r≠3 ∨ mark (wordAt V s ok start).val.1=true) ∧ allowed V mark s ok (start++[r]) rs

def region (V : Table S) (mark : S→Bool) (s : S) (ok : Valid b V) (w : List I4) : Set Point :=
  {z | ∃ v,allowed V mark s ok w v ∧ z∈(registered b V s ok).placed representation (chambers b V) (wordAt V s ok (w++v))}

/-- For an arbitrary erased-facet bit, equality of the ranked word data
carries each entire union of reachable chamber bodies to the corresponding
union. Validity, convexity or finiteness of the unions are separate tests. -/
theorem maps_grouped_regions (g : Motion) (m : S→Bool) (n : U→Bool) (s : S) (u : U)
    (ok : Valid b V) (oy : Valid b Y) (align : rankAlignment g m n s u ok oy) (w : List I4) :
    g.toEquiv '' region V m s ok w=region Y n u oy w := by
  have moves (v : List I4) :
      g.toEquiv '' (registered b V s ok).placed representation (chambers b V) (wordAt V s ok v)=
      (registered b Y u oy).placed representation (chambers b Y) (wordAt Y u oy v) := by
    let x := wordAt V s ok v
    let y := wordAt Y u oy v
    have tag := congrArg Prod.fst (align v).1
    change V.tag x.val.1=Y.tag y.val.1 at tag
    have comp := (fits_corners g x y tag).mp (align v).2
    change g.toEquiv '' ((representation.motion x.val.2).toEquiv '' baseBody b (V.tag x.val.1))=_
    rw [Set.image_image,tag]
    change (representation.motion (asElement g*x.val.2)).toEquiv '' _=_
    rw [comp]; rfl
  have paths (v a : List I4) : allowed V m s ok a v ↔ allowed Y n u oy a v := by
    induction v generalizing a with
    | nil => rfl
    | cons r v ih =>
      have e := congrArg Prod.snd (align a).1
      change m (wordAt V s ok a).val.1=n (wordAt Y u oy a).val.1 at e
      simp only [allowed,e,ih]
  ext p
  obtain ⟨z,rfl⟩ := g.toEquiv.surjective p
  rw [g.toEquiv.injective.mem_set_image]
  change (∃ v,_ ∧ _) ↔ (∃ v,_ ∧ _)
  apply exists_congr; intro v
  rw [paths]
  rw [←moves (w++v),g.toEquiv.injective.mem_set_image]

end
end SquareHex.MixedMoves.Marked
#print axioms SquareHex.MixedMoves.Marked.synchronized
#print axioms SquareHex.MixedMoves.Marked.maps_grouped_regions
