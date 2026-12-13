import TwinCanonicalKeys
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
open Set _root_.Census _root_.Census.Geometry Canonical
open private allBelow_spec from FrontierPackedReader
def compareBits {n : Nat} [NeZero n] (l r : Fin n→Nat) (w z : Nat) :=
  Packed.allBelow (fun i=>let k : Fin n := ⟨i%n,Nat.mod_lt _ (NeZero.pos n)⟩;w.testBit (l k)==z.testBit (r k)) n
theorem compareBits_sound {n : Nat} [NeZero n] {l r : Fin n→Nat} {w z : Nat}
    (h : compareBits l r w z=true) (i : Fin n) : w.testBit (l i)=z.testBit (r i) := by
  have e:=allBelow_spec h i.isLt
  simpa [Nat.mod_eq_of_lt i.isLt] using e
def positive137 (i : Fin 837) :=
  let k:=key137 i
  let u:=repIndex k
  decide (k.val<423) && (decide (u=i) || compareBits P137x137.C2.lhs P137x137.C2.rhs (R137.word u) (R137.word i))
def positive139 (i : Fin 837) :=
  let k:=key139 i
  let u:=repIndex k
  if k.val<423 then compareBits P137x139.C0.lhs P137x139.C0.rhs (R137.word u) (R139.word i)
  else decide (u=i) || compareBits P139x139.C2.lhs P139x139.C2.rhs (R139.word u) (R139.word i)
theorem left_checked : Packed.allBelow (fun i=>positive137 ⟨i%837,Nat.mod_lt _ (by decide)⟩) 837=true := by decide +kernel
theorem right_checked : Packed.allBelow (fun i=>positive139 ⟨i%837,Nat.mod_lt _ (by decide)⟩) 837=true := by decide +kernel
theorem alignment (x : Settings) : ProperMaps (bodies (rep (label x))) (bodies x) := by
  rcases x with i|i
  · have h:=allBelow_spec left_checked i.isLt
    simp only [Nat.mod_eq_of_lt i.isLt,positive137,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    change ProperMaps (bodies (rep (key137 i))) (R137.fam (R137.word i))
    rw [rep,if_pos h.1]
    rcases h.2 with same|p
    · rw [same];exact ProperMaps.refl _
    · apply (P137x137.proper _ _).mpr;exact ⟨2,compareBits_sound (n:=27) p⟩
  · have h:=allBelow_spec right_checked i.isLt
    simp only [Nat.mod_eq_of_lt i.isLt,positive139] at h
    change ProperMaps (bodies (rep (key139 i))) (R139.fam (R139.word i))
    by_cases shared : (key139 i).val<423
    · rw [rep,if_pos shared];rw [if_pos shared] at h
      apply (P137x139.proper _ _).mpr;exact ⟨0,compareBits_sound (n:=45) h⟩
    · rw [rep,if_neg shared];rw [if_neg shared] at h
      simp only [Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with same|p
      · rw [same];exact ProperMaps.refl _
      · apply (P139x139.proper _ _).mpr;exact ⟨2,compareBits_sound (n:=27) p⟩
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.alignment
