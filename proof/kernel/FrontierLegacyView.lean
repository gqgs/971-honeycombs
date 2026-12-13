import FrontierLanguageTables
import SmallPhysicalCensus
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud SquareHex.KleinNearest
noncomputable section
structure LegacyView (Y : Set (Set Point)) (k : Code) where
  size : Nat
  root : Fin size
  T : Table (Fin size)
  mark : Fin size→Bool
  ok : Valid true T
  packet : ∀ a r,Nonempty (Packet true T a r)
  symmetric : erasedSymmetric (V:=T) mark
  walls : supportedCuts (s:=root) (ok:=ok) mark
  recover : allRecovered (groupFamily T root ok mark)=modelFamily T root ok
  physicalEq : Y=groupFamily T root ok mark
  connected : Connected T
  decoder : Reader T (language k).T mark (language k).mask
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
