import SmallRepresentatives
import SmallPair0
import SmallPair1
import SmallPair2
import SmallPair3
import SmallPair4
import SmallPair5
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal
noncomputable section
private theorem turn_between {S U} [Fintype S] [Fintype U] {T : Table S} {V : Table U} {m : S→Bool} {n : U→Bool}
    (R : Reader T V m n) (s : S) (u : U) (v : Valid true T) (z : Valid true V)
    (reach : R.read s=V.next u 2) (e : code true V u 2=2) :
    push RankTwo.turn (groupFamily T s v m)=groupFamily V u z n := by
  let x:=(registered true T s v).rootLabel
  let A:=registered true V u z
  let y:=A.cross A.rootLabel 2
  let I : Reader V V n n := ⟨id,fun _=>rfl,fun _ _=>rfl⟩
  have read : R.read x.val.1=I.read y.val.1 := reach
  obtain ⟨ps,h⟩:=E01.ReaderFamilies.short_of_readers R I read
  have pose : rootMotion x y=RankTwo.turn := by
    change (1*element true (code true V u 2))*(1:GroupOfMotions)⁻¹=RankTwo.turn
    rw [e];simp
  exact pose ▸ short_transports_unions m n x y h

/-- Each representative has a properly congruent presentation whose rank-two reflection gives the representative itself. -/
theorem mirror_source (i : Fin 13) : ∃ X,ProperMaps (rep i).family X ∧ push RankTwo.turn X=(rep i).family := by
  fin_cases i
  · exact ⟨X01.model.family,Pair0.proper.symm,
      turn_between Pair0.F 0 0 _ _ (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨X03.model.family,Pair1.proper.symm,
      turn_between Pair1.F 0 0 _ _ (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨X05.model.family,Pair2.proper.symm,
      turn_between Pair2.F 0 0 _ _ (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨X07.model.family,Pair3.proper.symm,
      turn_between Pair3.F 0 0 _ _ (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨X09.model.family,Pair4.proper.symm,
      turn_between Pair4.F 0 0 _ _ (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨X11.model.family,Pair5.proper.symm,
      turn_between Pair5.F 0 0 _ _ (by decide +kernel) (by decide +kernel)⟩
  · refine ⟨X12.model.family,ProperMaps.refl _,?_⟩
    exact SampleRankTwo.return_preserves_marks H4R1.T 0 H4R1.packetValid X12.mask _ (SampleRankTwo.single_return _ _ _ (by decide +kernel) (by decide +kernel))
  · refine ⟨X13.model.family,ProperMaps.refl _,?_⟩
    exact SampleRankTwo.return_preserves_marks H4R1.T 0 H4R1.packetValid X13.mask _ (SampleRankTwo.single_return _ _ _ (by decide +kernel) (by decide +kernel))
  · refine ⟨X14.model.family,ProperMaps.refl _,?_⟩
    exact SampleRankTwo.return_preserves_marks H4R1.T 0 H4R1.packetValid X14.mask _ (SampleRankTwo.single_return _ _ _ (by decide +kernel) (by decide +kernel))
  · refine ⟨X15.model.family,ProperMaps.refl _,?_⟩
    exact SampleRankTwo.return_preserves_marks H4R1.T 0 H4R1.packetValid X15.mask _ (SampleRankTwo.single_return _ _ _ (by decide +kernel) (by decide +kernel))
  · refine ⟨X16.model.family,ProperMaps.refl _,?_⟩
    exact SampleRankTwo.return_preserves_marks H4R1.T 0 H4R1.packetValid X16.mask _ (SampleRankTwo.single_return _ _ _ (by decide +kernel) (by decide +kernel))
  · refine ⟨X17.model.family,ProperMaps.refl _,?_⟩
    exact SampleRankTwo.return_preserves_marks H4R1.T 0 H4R1.packetValid X17.mask _ (SampleRankTwo.single_return _ _ _ (by decide +kernel) (by decide +kernel))
  · refine ⟨X18.model.family,ProperMaps.refl _,?_⟩
    exact SampleRankTwo.return_preserves_marks H4R1.T 0 H4R1.packetValid X18.mask _ (SampleRankTwo.single_return _ _ _ (by decide +kernel) (by decide +kernel))

theorem mirror_upgrade {Y Z : Set (Set Point)} (mirror : ∃ X,ProperMaps Y X ∧ push RankTwo.turn X=Y)
    (h : Census.FullMaps Y Z) : ProperMaps Y Z := by
  obtain ⟨X,between,e⟩:=mirror
  obtain ⟨g,eq⟩:=h
  rcases RankTwo.proper_choice g with yes|yes
  · exact ⟨g,eq,yes⟩
  · exact between.trans ⟨g*RankTwo.turn,by rw [push_mul,e,eq],yes⟩

theorem representative_no_split (i : Fin 13) (Z : Set (Set Point)) (h : Census.FullMaps (rep i).family Z) :
    ProperMaps (rep i).family Z := mirror_upgrade (mirror_source i) h
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.mirror_source
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.representative_no_split
