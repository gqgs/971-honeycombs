import SevenH7R1
import SmallActualMirrors
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.M1
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H7R1
theorem no_split (m : Fin 88→Bool) (Z : Set (Set Point))
    (eq : Census.FullMaps (groupFamily T 0 packetValid m) Z) : ProperMaps (groupFamily T 0 packetValid m) Z := by
  let I : Reader T T m m := ⟨id,fun _=>rfl,fun _ _=>rfl⟩
  apply mirror_upgrade _ eq
  refine ⟨groupFamily T (T.next 0 2) packetValid m,?_,?_⟩
  · apply ProperMaps.symm
    exact aligned_even I _ 0 packetValid packetValid [2,3,2,3,1,2,1,3,2,3,1,2,0,3,1,2,3,1,2,3,1,2,3,0] (by change stateWalk T 0 [2,3,2,3,1,2,1,3,2,3,1,2,0,3,1,2,3,1,2,3,1,2,3,0]=T.next 0 2;decide +kernel) (by decide +kernel)
  · let A:=registered true T 0 packetValid
    let x:=(registered true T (T.next 0 2) packetValid).rootLabel
    let y:=A.cross A.rootLabel 2
    have read : I.read x.val.1=I.read y.val.1 := rfl
    obtain ⟨ps,h⟩:=E01.ReaderFamilies.short_of_readers I I read
    have pose : rootMotion x y=RankTwo.turn := by
      change (1*element true (code true T 0 2))*(1:GroupOfMotions)⁻¹=RankTwo.turn
      rw [show code true T 0 2=2 by decide +kernel];simp
    exact pose ▸ short_transports_unions m m x y h
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.M1
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.M1.no_split
