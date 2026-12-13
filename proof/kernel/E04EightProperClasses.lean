import MixedRankTwoOrientation
import E01E04RankTwoReturn

namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords
open Set Census Census.Geometry Canonical
noncomputable section

theorem reversing_symmetry (k : Settings) : push RankTwo.turn (settingFamily k)=settingFamily k ∧
    ¬preservesOrientation (representation.motion RankTwo.turn) :=
  ⟨SampleRankTwo.fixes_family k,RankTwo.turn_reverses⟩

/-- When a full ambient equivalence reverses orientation, precompose it
with the verified rank-two return of its source family. -/
theorem proper_iff_full (i j : Settings) :
    (∃ g : GroupOfMotions,push g (settingFamily i)=settingFamily j ∧ preservesOrientation (representation.motion g)) ↔
    (∃ g : GroupOfMotions,push g (settingFamily i)=settingFamily j) := by
  constructor
  · rintro ⟨g,eq,_⟩;exact ⟨g,eq⟩
  · rintro ⟨g,eq⟩
    rcases RankTwo.proper_choice g with pos|pos
    · exact ⟨g,eq,pos⟩
    · exact ⟨g*RankTwo.turn,by rw [push_mul,(reversing_symmetry i).1,eq],pos⟩

def properSetoid : Setoid Settings where
  r i j := ∃ g : GroupOfMotions,push g (settingFamily i)=settingFamily j ∧ preservesOrientation (representation.motion g)
  iseqv := ⟨fun i=>(proper_iff_full i i).mpr (ambientSetoid.refl i),
    fun h=>(proper_iff_full ..).mpr (ambientSetoid.symm ((proper_iff_full ..).mp h)),
    fun h k=>(proper_iff_full ..).mpr (ambientSetoid.trans ((proper_iff_full ..).mp h) ((proper_iff_full ..).mp k))⟩

theorem proper_eq_full : properSetoid=ambientSetoid := Setoid.ext proper_iff_full

theorem thirty_eight_realized_eight_proper_classes :
    (∀ k : Settings, ∃ (I : Type) (B : I → Set Triple),
      PhysicalTiling (length true) B ∧ settingFamily k=bodyFamily B) ∧
    Nat.card Settings=38 ∧ Nat.card (Quotient ambientSetoid)=8 ∧ Nat.card (Quotient properSetoid)=8 := by
  rw [proper_eq_full]
  obtain ⟨tilings,settings,full⟩:=thirty_eight_realized_eight_classes
  exact ⟨tilings,settings,full,full⟩

end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.reversing_symmetry
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.proper_iff_full
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.proper_eq_full
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.thirty_eight_realized_eight_proper_classes
