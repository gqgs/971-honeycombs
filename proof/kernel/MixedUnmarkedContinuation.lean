import MixedAtomicCorrespondence

/-! A rooted flag and its successor can be specified using only native body
geometry. The flag set is meaningful without a register and is natural under
unmarked motions. Existence and uniqueness of its crossing are proved when
the recovered atomic body set has a packet-certified physical registration. -/
namespace SquareHex.MixedMoves.Marked
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal FreeInventory.Variable.Polygon
noncomputable section

abbrev PhysicalFlag := I4×(I4→Point)
def geometryFlags (b : Bool) (atoms : Set (Set Point)) : Set PhysicalFlag :=
  {F | ∃ t,∃ g : Motion,g.toEquiv '' pointHull (modelPoints b t)∈atoms ∧
    F=(t,fun j=>g.toEquiv (sourcePoint b t j))}

private theorem flags_map (b : Bool) (atoms targets : Set (Set Point)) (h : Motion)
    (eq : (fun A : Set Point=>h.toEquiv '' A) '' atoms=targets) :
    moveFlag h '' geometryFlags b atoms=geometryFlags b targets := by
  have incl {A B : Set (Set Point)} (g : Motion) (map : (fun X : Set Point=>g.toEquiv '' X) '' A=B) :
      ∀ F∈geometryFlags b A,moveFlag g F∈geometryFlags b B := by
    rintro _ ⟨t,k,hk,rfl⟩
    refine ⟨t,k.then g,?_,rfl⟩
    rw [←map]
    exact ⟨_,hk,image_image ..⟩
  apply Subset.antisymm
  · rintro _ ⟨F,hF,rfl⟩; exact incl h eq F hF
  intro F mem
  have inverse : (fun X : Set Point=>h.inv.toEquiv '' X) '' targets=atoms := by
    rw [←eq,image_image]
    change (fun x : Set Point=>h.toEquiv.symm '' (h.toEquiv '' x)) '' atoms=atoms
    simp
  refine ⟨moveFlag h.inv F,incl h.inv inverse F mem,?_⟩
  exact Prod.ext rfl (funext fun j=>h.toEquiv.apply_symm_apply _)

/-- Applies also to an unregistered target or source presentation. Only the
unmarked native body equivalence is supplied. -/
theorem unregistered_flags {I J : Type*} (b : Bool) (P : I→PresentedGroup) (Q : J→PresentedGroup)
    (h : Motion) (eq : (fun X : Set Point=>h.toEquiv '' X) '' bodies P=bodies Q) :
    moveFlag h '' geometryFlags b (nativeAtoms P)=geometryFlags b (nativeAtoms Q) :=
  flags_map b _ _ h (atoms_of_native P Q h eq)

private theorem representative (b : Bool) (t : I4) :
    ∃ (n : Nat) (V : Table (Fin n)) (s : Fin n) (ok : Valid b V) (x : FlagLabel V s ok),
      V.tag x.val.1=t ∧ x.val.2=1 := by
  cases b with
  | false =>
    have has : Function.Surjective firstFour.tag := by unfold Function.Surjective; decide
    obtain ⟨s,tag⟩ := has t
    exact ⟨20,firstFour,s,first_valid.1,(registered false firstFour s first_valid.1).rootLabel,tag,rfl⟩
  | true =>
    have has : Function.Surjective firstFive.tag := by unfold Function.Surjective; decide
    obtain ⟨s,tag⟩ := has t
    exact ⟨22,firstFive,s,first_valid.2,(registered true firstFive s first_valid.2).rootLabel,tag,rfl⟩

variable {S : Type*} {b : Bool} {V : Table S} {s : S} {ok : Valid b V}

def physicalTuple (x : FlagLabel V s ok) : PhysicalFlag := (V.tag x.val.1,fun j=>corner j x)

theorem recover_all_flags : geometryFlags b (modelFamily V s ok)=flagCloud V s ok := by
  ext F
  constructor
  · rintro ⟨t,g,⟨y,body⟩,rfl⟩
    obtain ⟨n,W,w,ow,x,tag,placement⟩ := representative b t
    have source : modeledBody x=pointHull (modelPoints b t) := by
      unfold modeledBody modeledSites; rw [placement,tag]
      change pointHull (id '' modelPoints b t)=_; rw [image_id]
    have aligned := match_in_body g x y (source ▸ body.symm)
    obtain ⟨z,orient,corners⟩ := aligned
    refine ⟨z,Prod.ext (orient.symm.trans tag) (funext fun j=>?_)⟩
    have same := (corners j).symm
    simpa only [KleinFans.corner,placement,tag] using same
  · rintro ⟨x,rfl⟩
    refine ⟨_,representation.motion x.val.2,?_,rfl⟩
    rw [send_hull _ (model_points_finite ..)]
    exact mem_range_self x

def CrossesAt (r : I4) (F H : PhysicalFlag) := H≠F ∧ ∀ j,j≠r → H.2 j=F.2 j

/-- The other geometrically admissible tuple sharing the three retained
points is recovered uniquely. No bit, target label or continuation is supplied. -/
theorem native_successor {I : Type*} [Finite S] (P : I→PresentedGroup)
    (atoms : modelFamily V s ok=nativeAtoms P) (packets : ∀ a r,Nonempty (Packet b V a r))
    {F : PhysicalFlag} (mem : F∈geometryFlags b (nativeAtoms P)) (r : I4) :
    ∃! H,H∈geometryFlags b (nativeAtoms P) ∧ CrossesAt r F H := by
  rw [←atoms,recover_all_flags] at mem ⊢
  obtain ⟨x,rfl⟩ := mem
  let y := (registered b V s ok).cross x r
  refine ⟨physicalTuple y,⟨mem_range_self y,?_,fun j ne=>corner_stay j x r ne.symm⟩,?_⟩
  · intro eq
    have h := congrFun (congrArg Prod.snd eq) r
    change KleinFans.corner r y=KleinFans.corner r x at h
    exact corner_away r x (h ▸ corner_inside r y)
  · rintro H ⟨⟨z,rfl⟩,diff,h⟩
    have shared (j) (ne : j≠r) : corner j x∈(registered b V s ok).placed representation (chambers b V) z := by
      have eq : KleinFans.corner j z=KleinFans.corner j x := h j ne
      exact eq ▸ corner_inside j z
    rcases (panel_incidence packets x z r).mp shared with eq|eq
    · subst z; exact False.elim (diff rfl)
    · exact congrArg physicalTuple eq

def physicalPath (cloud : Set PhysicalFlag) : List I4→PhysicalFlag→PhysicalFlag→Prop
  | [],F,H=>H=F
  | r::w,F,H=>∃ G∈cloud,CrossesAt r F G ∧ physicalPath cloud w G H

def endpoint (x : FlagLabel V s ok) : List I4→FlagLabel V s ok
  | []=>x
  | r::w=>endpoint ((registered b V s ok).cross x r) w

private theorem move_injective (g : Motion) : Function.Injective (moveFlag g) := by
  rintro ⟨t,f⟩ ⟨u,h⟩ eq
  have left := congrArg (fun P : PhysicalFlag=>P.1) eq
  have right := congrArg (fun P : PhysicalFlag=>P.2) eq
  exact Prod.ext left (funext fun j=>g.toEquiv.injective (congrFun right j))

private theorem move_cross (g : Motion) (F H : PhysicalFlag) (r : I4) :
    CrossesAt r (moveFlag g F) (moveFlag g H) ↔ CrossesAt r F H := by
  constructor
  · rintro ⟨ne,h⟩
    exact ⟨fun eq=>ne (congrArg _ eq),fun j hj=>g.toEquiv.injective (h j hj)⟩
  · rintro ⟨ne,h⟩; exact ⟨fun eq=>ne (move_injective g eq),fun j hj=>congrArg g.toEquiv (h j hj)⟩

private theorem mapped_path (g : Motion) (A : Set PhysicalFlag) (w : List I4) (F H : PhysicalFlag) :
    physicalPath (moveFlag g '' A) w (moveFlag g F) H ↔ ∃ z,physicalPath A w F z ∧ H=moveFlag g z := by
  induction w generalizing F with
  | nil => exact ⟨fun h=>⟨F,rfl,h⟩,fun ⟨_,e,id⟩=>e ▸ id⟩
  | cons r w ih =>
    constructor
    · rintro ⟨_,⟨u,mem,rfl⟩,edge,path⟩
      obtain ⟨v,walk,id⟩ := (ih u).mp path
      exact ⟨v,⟨u,mem,(move_cross g F u r).mp edge,walk⟩,id⟩
    · rintro ⟨v,⟨u,mem,edge,walk⟩,id⟩
      exact ⟨moveFlag g u,mem_image_of_mem _ mem,(move_cross g F u r).mpr edge,(ih u).mpr ⟨v,walk,id⟩⟩

theorem registered_path {I : Type*} [Finite S] (P : I→PresentedGroup)
    (atoms : modelFamily V s ok=nativeAtoms P) (packets : ∀ a r,Nonempty (Packet b V a r))
    (x : FlagLabel V s ok) (w : List I4) (H : PhysicalFlag) :
    physicalPath (geometryFlags b (nativeAtoms P)) w (physicalTuple x) H ↔ H=physicalTuple (endpoint x w) := by
  have flag (y : FlagLabel V s ok) : physicalTuple y∈geometryFlags b (nativeAtoms P) := by
    rw [←atoms,recover_all_flags]; exact mem_range_self y
  induction w generalizing x with
  | nil => rfl
  | cons r w ih =>
    let y := (registered b V s ok).cross x r
    have edge : CrossesAt r (physicalTuple x) (physicalTuple y) := by
      refine ⟨?_,fun j ne=>corner_stay j x r ne.symm⟩
      intro eq
      have h : KleinFans.corner r y=KleinFans.corner r x := congrFun (congrArg Prod.snd eq) r
      exact corner_away r x (h ▸ corner_inside r y)
    constructor
    · rintro ⟨G,mem,cross,path⟩
      have id := (native_successor P atoms packets (flag x) r).unique ⟨mem,cross⟩ ⟨flag y,edge⟩
      exact (ih y).mp (id ▸ path)
    · intro id; exact ⟨_,flag y,edge,(ih y).mpr id⟩

/-- No target register is needed. Starting from the actual image of one
root, an unmarked native motion forces the endpoint of every physical word. -/
theorem unregistered_rooted_word {I J : Type*} [Finite S] (P : I→PresentedGroup) (Q : J→PresentedGroup)
    (atoms : modelFamily V s ok=nativeAtoms P) (packets : ∀ a r,Nonempty (Packet b V a r))
    (g : Motion) (eq : (fun X : Set Point=>g.toEquiv '' X) '' bodies P=bodies Q)
    (x : FlagLabel V s ok) (w : List I4) (H : PhysicalFlag) :
    physicalPath (geometryFlags b (nativeAtoms Q)) w (moveFlag g (physicalTuple x)) H ↔
      H=moveFlag g (physicalTuple (endpoint x w)) := by
  rw [←unregistered_flags b P Q g eq,mapped_path]
  constructor
  · rintro ⟨z,path,id⟩; exact (registered_path P atoms packets x w z).mp path ▸ id
  · intro id; exact ⟨_,(registered_path P atoms packets x w _).mpr rfl,id⟩

end
end SquareHex.MixedMoves.Marked
#print axioms SquareHex.MixedMoves.Marked.unregistered_flags
#print axioms SquareHex.MixedMoves.Marked.recover_all_flags
#print axioms SquareHex.MixedMoves.Marked.native_successor
#print axioms SquareHex.MixedMoves.Marked.registered_path
#print axioms SquareHex.MixedMoves.Marked.unregistered_rooted_word
