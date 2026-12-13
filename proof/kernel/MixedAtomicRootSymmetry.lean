import MixedAtomicPhysicalTiling

namespace SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical
open Set Census.Geometry KleinFans Template Internal Canonical
noncomputable section
set_option maxRecDepth 65536

def tagFingerprint {S : Type*} (T : Table S) (a : S) (ws : List (List I4)) : Nat :=
  ws.foldr (fun w c => (T.tag (stateWalk T a w)).val + 4*c) 0

theorem observation {S U M : Type*} {V : Table S} {Y : Table U} {m : S→M} {n : U→M}
    {s t ps} (c : shortChecks V Y m n s t ps) {a b} (ab : (a,b)∈ps) (w : List I4) :
    (stateWalk V a w,stateWalk Y b w)∈ps := by
  induction w generalizing a b with
  | nil => exact ab
  | cons r w ih => exact ih ((c.2 _ ab).2 r)

theorem same_signature {S U M : Type*} {V : Table S} {Y : Table U} {m : S→M} {n : U→M}
    {s t ps} (c : shortChecks V Y m n s t ps) {a b} (ab : (a,b)∈ps) (ws : List (List I4)) :
    tagFingerprint V a ws=tagFingerprint Y b ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have tag := congrArg (fun z : I4 × M => z.1.val) (c.2 _ (observation c ab w)).1
    exact congrArg₂ Nat.add tag (congrArg (4*·) ih)

private theorem diagonal {S : Type*} [Fintype S] (T : Table S) (a : S) :
    ∃ ps, shortChecks T T (fun _=>false) (fun _=>false) a a ps := by
  classical
  let ps := Finset.univ.filter (fun p : S × S=>p.1=p.2)
  refine ⟨ps,by simp [ps],?_⟩
  rintro ⟨i,j⟩ mem
  have eq : i=j := by simpa [ps] using mem
  subst j
  exact ⟨rfl,fun _ => by simp [ps]⟩

/-- A finite list of measured tag words isolating the root identifies the
full unmarked atomic group with the recorded returns at either mixed metric. -/
theorem symmetry_iff_return {S : Type*} [Fintype S] {b : Bool} {T : Table S} {s : S}
    {ok : Valid b T} (pk : ∀ a r, Nonempty (Packet b T a r)) (ws : List (List I4))
    (isolated : ∀ t, tagFingerprint T s ws=tagFingerprint T t ws → s=t) (g : GroupOfMotions) :
    push g (bodyFamily (cells (s:=s) (ok:=ok)))=bodyFamily (cells (s:=s) (ok:=ok)) ↔
      g∈(registered b T s ok).returns := by
  let A := registered b T s ok
  rw [native_family pk]
  change ((fun B : Set Point => (representation.motion g).toEquiv '' B) '' _) = _ ↔ _
  rw [atomic_motion_iff pk pk A.rootLabel]
  constructor
  · rintro ⟨y,pose,_,cert⟩
    have state : s=y.val.1 := isolated _ (same_signature cert cert.1 ws)
    have gm : g=y.val.2 := by
      apply Subtype.ext
      have k : rootMotion A.rootLabel y = y.val.2 := by change y.val.2 * (1 : GroupOfMotions)⁻¹=y.val.2;simp
      rw [k] at pose
      exact pose
    have pair : (s,g)=y.val := Prod.ext state gm
    change A.system.Walk (s,1) (s,g)
    rw [pair]
    exact y.property
  · intro h
    let y : A.Label := ⟨(s,g),h⟩
    have k : rootMotion A.rootLabel y = g := by change g * (1 : GroupOfMotions)⁻¹=g;simp
    exact ⟨y,by rw [k],diagonal T s⟩

end
end SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical.symmetry_iff_return
