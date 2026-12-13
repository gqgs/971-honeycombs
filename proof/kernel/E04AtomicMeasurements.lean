import E04AtomicRead00
import E04AtomicRead06
import E04AtomicRead12
import E04AtomicRead18
import E04AtomicRead24
import E04AtomicRead30
import E04AtomicRead36
import E04AtomicRead42
import E04AtomicRead48
import E04AtomicRead54
import E04AtomicRead60
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04
theorem read_ok : ∀ a, decode (signature T a probes)=a := by
  rw [table_eq]
  intro a
  fin_cases a
  · exact read00
  · exact read01
  · exact read02
  · exact read03
  · exact read04
  · exact read05
  · exact read06
  · exact read07
  · exact read08
  · exact read09
  · exact read10
  · exact read11
  · exact read12
  · exact read13
  · exact read14
  · exact read15
  · exact read16
  · exact read17
  · exact read18
  · exact read19
  · exact read20
  · exact read21
  · exact read22
  · exact read23
  · exact read24
  · exact read25
  · exact read26
  · exact read27
  · exact read28
  · exact read29
  · exact read30
  · exact read31
  · exact read32
  · exact read33
  · exact read34
  · exact read35
  · exact read36
  · exact read37
  · exact read38
  · exact read39
  · exact read40
  · exact read41
  · exact read42
  · exact read43
  · exact read44
  · exact read45
  · exact read46
  · exact read47
  · exact read48
  · exact read49
  · exact read50
  · exact read51
  · exact read52
  · exact read53
  · exact read54
  · exact read55
  · exact read56
  · exact read57
  · exact read58
  · exact read59
  · exact read60
  · exact read61
  · exact read62
  · exact read63
  · exact read64
  · exact read65
end SquareHex.MixedMoves.Marked.NativeWalls.E04
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.read_ok
