import MixedTemplateSeparation

/-! Place a separated template over a possibly nonfree recorded component.
Rebasing at any of its flags uses the inverse of its measured placement. -/
namespace SquareHex.MixedMoves.Template
open Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon Set
noncomputable section

theorem compose_lifts (g h : GroupOfMotions) : motionLift (representation.motion (g*h))=
    (motionLift (representation.motion g)).comp (motionLift (representation.motion h)) := by
  apply LinearMap.ext_on_range (frame_spans false 0)
  intro i; simp [frame,motion_lift]; rfl

theorem one_lift : motionLift (representation.motion 1)=LinearMap.id := by
  apply LinearMap.ext_on_range (frame_spans false 0)
  intro i; rw [frame,motion_lift]; rfl

def linearPlacement (g : GroupOfMotions) : R4 ≃ₗ[ℝ] R4 :=
  LinearEquiv.ofLinear (motionLift (representation.motion g)) (motionLift (representation.motion g⁻¹))
    (by rw [←compose_lifts,mul_inv_cancel,one_lift]) (by rw [←compose_lifts,inv_mul_cancel,one_lift])

theorem ray_spans (b : Bool) (t : I4) : Submodule.span ℝ (range (Panels.ray b t))=⊤ := by
  have li : LinearIndependent ℝ (Panels.ray b t) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    change combine c (Panels.ray b t)=0 at hc
    have h := Panels.wall_combination b t j c
    rw [hc,map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (by unfold Panels.scale; split <;> norm_num)
  exact li.span_eq_top_of_card_eq_finrank' (by simp)

variable {I S : Type*} {b : Bool} {T : Atlas I} {k : ℕ} {B : Bank I k}
variable (H : Checked b T) (sep : Separated b T B)

include sep in
theorem cones_faithful (t u : I) (tags : T.tag t=T.tag u)
    (pos : placement H t=placement H u) : t=u := by
  by_contra ne
  obtain ⟨L,nonzero,lo,hi⟩ := separates H sep ne
  have same (j) : developedRay H t j=developedRay H u j := by simp [developedRay,tags,pos]
  have eq : L.comp (motionLift (representation.motion (placement H t)))=0 := by
    apply LinearMap.ext_on_range (ray_spans b (T.tag t))
    intro j
    change L (developedRay H t j)=0
    exact le_antisymm (same j ▸ hi j) (lo j)
  apply nonzero
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (linearPlacement (placement H t)).surjective v
  exact DFunLike.congr_fun eq x

def projection (T : Atlas I) (V : Table S) (p : I→S) : Prop :=
  (∀ t,T.tag t=V.tag (p t)) ∧ (∀ t r,r≠T.omitted → p (T.turn t r)=V.next (p t) r)

private theorem decode : ∀ b e, let m := reads b e
    findCode b m.src m.rank m.dst=e := by decide

include H in
theorem letters_match (V : Table S) {p : I→S} (hp : projection T V p) (t : I) (r : I4)
    (hr : r≠T.omitted) : code b V (p t) r=T.letter t r := by
  have ty := H.labels t r hr
  unfold code
  rw [←hp.2 t r hr,←hp.1,←hp.1]
  have h := decode b (T.letter t r)
  simpa only [ty.1,ty.2.1,ty.2.2] using h

/-- The whole lifted residue over any template projector, for any root flag
of that projector. Its frames are actual hyperbolic isometries. -/
def projected (V : Table S) (root : S) (ok : Valid b V) {p : I→S} (hp : projection T V p)
    (back : ∀ t r, r≠T.omitted → T.turn (T.turn t r) r=t)
    (x : (registered b V root ok).Label) (a : I) (atRoot : p a=x.val.1) :
    SquareHex.Lift.Record.Chart (registered b V root ok) T.omitted I x where
  start := a
  next := T.turn
  proj := p
  frame t := (placement H a)⁻¹*placement H t
  rootState := atRoot
  rootFrame := inv_mul_cancel _
  connected t := by
    have sym : Symmetric T.kept := by
      rintro _ _ ⟨r,ne,rfl⟩
      exact ⟨r,ne,back _ _ ne⟩
    exact (Relation.ReflTransGen.symmetric sym (H.paths a)).trans (H.paths t)
  states := hp.2
  products t r hr := by
    change (placement H a)⁻¹*placement H (T.turn t r)=_ * element b (code b V (p t) r)
    rw [placement_step H t r hr,letters_match H V hp t r hr,mul_assoc]
  distinguish := by
    intro t u eq
    have state := congrArg Prod.fst eq
    have pose := congrArg Prod.snd eq
    exact cones_faithful H sep t u ((hp.1 t).trans ((congrArg V.tag state).trans (hp.1 u).symm)) (mul_left_cancel pose)

theorem lifted_exact (V : Table S) (root : S) (ok : Valid b V) {p : I→S} (hp : projection T V p)
    (back : ∀ t r, r≠T.omitted → T.turn (T.turn t r) r=t)
    (x : (registered b V root ok).Label) (a : I) (atRoot : p a=x.val.1)
    (y : (registered b V root ok).Label) :
    (registered b V root ok).residue T.omitted x y ↔ ∃! t,
      (projected H sep V root ok hp back x a atRoot).label t=y := by
  let C := projected H sep V root ok hp back x a atRoot
  rw [C.exact_residue]
  exact ⟨fun ⟨t,h⟩=>⟨t,h,fun u hu=>C.injective (hu.trans h.symm)⟩,fun h=>h.exists⟩

/-- A finite checked chart over the given state and held rank. The projector
may identify flags, while physical placements separate its fibers. -/
structure Packet {S : Type*} (b : Bool) (V : Table S) (s : S) (r : I4) where
  size : ℕ
  width : ℕ
  atlas : Atlas (Fin size)
  bank : Bank (Fin size) width
  checked : Checked b atlas
  separated : Separated b atlas bank
  image : Fin size → S
  preserves : projection atlas V image
  back : ∀ t j,j≠atlas.omitted → atlas.turn (atlas.turn t j) j=t
  held : atlas.omitted=r
  start : Fin size
  atState : image start=s

def Packet.chart {V : Table S} {s : S} {r : I4} (Q : Packet b V s r) (root : S)
    (ok : Valid b V) (x : (registered b V root ok).Label) (atState : s=x.val.1) :
    SquareHex.Lift.Record.Chart (registered b V root ok) r (Fin Q.size) x := by
  exact Eq.mp (congrArg (fun d=>SquareHex.Lift.Record.Chart (registered b V root ok) d (Fin Q.size) x) Q.held)
    (projected Q.checked Q.separated V root ok Q.preserves Q.back x Q.start (Q.atState.trans atState))

theorem packet_residue {V : Table S} {s : S} {r : I4} (Q : Packet b V s r) (root : S)
    (ok : Valid b V) (x : (registered b V root ok).Label) (atState : s=x.val.1)
    (y : (registered b V root ok).Label) :
    (registered b V root ok).residue r x y ↔ ∃! t : Fin Q.size,(Q.chart root ok x atState).label t=y := by
  let C := Q.chart root ok x atState
  rw [C.exact_residue]
  exact ⟨fun ⟨t,h⟩=>⟨t,h,fun u hu=>C.injective (hu.trans h.symm)⟩,fun h=>h.exists⟩

/-- Transfer a checked local component along a map into the actual quotient.
Only the retained named ranks must be preserved. -/
def Packet.map {S U : Type*} {V : Table S} {Y : Table U} {s : S} {r : I4}
    (Q : Packet b V s r) (f : S→U) (color : ∀ v,V.tag v=Y.tag (f v))
    (moves : ∀ v j,j≠r → f (V.next v j)=Y.next (f v) j) : Packet b Y (f s) r where
  size := Q.size
  width := Q.width
  atlas := Q.atlas
  bank := Q.bank
  checked := Q.checked
  separated := Q.separated
  image := f ∘ Q.image
  preserves := ⟨fun t=>(Q.preserves.1 t).trans (color _),fun t j ne=>by
    change f (Q.image (Q.atlas.turn t j))=_
    rw [Q.preserves.2 t j ne]; exact moves _ _ (Q.held ▸ ne)⟩
  back := Q.back
  held := Q.held
  start := Q.start
  atState := congrArg f Q.atState

end
end SquareHex.MixedMoves.Template
#print axioms SquareHex.MixedMoves.Template.cones_faithful
#print axioms SquareHex.MixedMoves.Template.lifted_exact
#print axioms SquareHex.MixedMoves.Template.packet_residue
