import NativeLiftH10Words00
import NativeLiftH10Words08
import NativeLiftH10Words16
import NativeLiftH10Words24
import NativeLiftH10Words32
import NativeLiftH10Words40
import NativeLiftH10Words48
import NativeLiftH10Words56
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H10
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def word5 : Fin 10→Nat := ![0,0,0,0,0,0,0,0,0,0]
theorem numericPart5 (a : Fin 10) (k : Fin 2) : pass5 k a=true →
    pulledWord (hd.source (column5 a)) (table k) (targetWord k) hd.read=word5 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass5 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 0 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 1 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 0 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 1 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 0 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 1 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 0 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 1 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 0 9 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass5 1 9 ≠ true) contra)
def word6 : Fin 10→Nat := ![0,0,0,0,32,0,0,64,32,64]
theorem numericPart6 (a : Fin 10) (k : Fin 2) : pass6 k a=true →
    pulledWord (hd.source (column6 a)) (table k) (targetWord k) hd.read=word6 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass6 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass6 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass6 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass6 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass6 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass6 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass6 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass6 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass6 0 4 ≠ true) contra)
  · intro _;exact literal64
  · intro contra;exact False.elim ((by decide +kernel : pass6 0 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass6 1 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass6 0 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass6 1 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass6 0 7 ≠ true) contra)
  · intro _;exact literal67
  · intro contra;exact False.elim ((by decide +kernel : pass6 0 8 ≠ true) contra)
  · intro _;exact literal68
  · intro contra;exact False.elim ((by decide +kernel : pass6 0 9 ≠ true) contra)
  · intro _;exact literal69
def word7 : Fin 10→Nat := ![0,0,0,0,0,0,0,0,32768,32768]
theorem numericPart7 (a : Fin 10) (k : Fin 2) : pass7 k a=true →
    pulledWord (hd.source (column7 a)) (table k) (targetWord k) hd.read=word7 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass7 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 0 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 1 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 0 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 1 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 0 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass7 1 7 ≠ true) contra)
  · intro _;exact literal78
  · intro contra;exact False.elim ((by decide +kernel : pass7 1 8 ≠ true) contra)
  · intro _;exact literal79
  · intro contra;exact False.elim ((by decide +kernel : pass7 1 9 ≠ true) contra)
def word8 : Fin 10→Nat := ![32768,32768,32,0,0,64,32,64,0,0]
theorem numericPart8 (a : Fin 10) (k : Fin 2) : pass8 k a=true →
    pulledWord (hd.source (column8 a)) (table k) (targetWord k) hd.read=word8 a := by
  fin_cases a <;> fin_cases k
  · intro _;exact literal80
  · intro contra;exact False.elim ((by decide +kernel : pass8 1 0 ≠ true) contra)
  · intro _;exact literal81
  · intro contra;exact False.elim ((by decide +kernel : pass8 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass8 0 2 ≠ true) contra)
  · intro _;exact literal82
  · intro contra;exact False.elim ((by decide +kernel : pass8 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass8 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass8 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass8 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass8 0 5 ≠ true) contra)
  · intro _;exact literal85
  · intro contra;exact False.elim ((by decide +kernel : pass8 0 6 ≠ true) contra)
  · intro _;exact literal86
  · intro contra;exact False.elim ((by decide +kernel : pass8 0 7 ≠ true) contra)
  · intro _;exact literal87
  · intro contra;exact False.elim ((by decide +kernel : pass8 0 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass8 1 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass8 0 9 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass8 1 9 ≠ true) contra)
def word9 : Fin 10→Nat := ![0,0,0,0,0,0,0,0,32768,32768]
theorem numericPart9 (a : Fin 10) (k : Fin 2) : pass9 k a=true →
    pulledWord (hd.source (column9 a)) (table k) (targetWord k) hd.read=word9 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass9 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 0 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 1 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 0 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 1 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 0 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass9 1 7 ≠ true) contra)
  · intro _;exact literal98
  · intro contra;exact False.elim ((by decide +kernel : pass9 1 8 ≠ true) contra)
  · intro _;exact literal99
  · intro contra;exact False.elim ((by decide +kernel : pass9 1 9 ≠ true) contra)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H10
