import NativeLiftH09Words00
import NativeLiftH09Words08
import NativeLiftH09Words16
import NativeLiftH09Words24
import NativeLiftH09Words32
import NativeLiftH09Words40
import NativeLiftH09Words48
import NativeLiftH09Words56
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H09
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def word15 : Fin 10→Nat := ![0,0,0,0,0,0,32768,32768,0,0]
theorem numericPart15 (a : Fin 10) (k : Fin 2) : pass15 k a=true →
    pulledWord (hd.source (column15 a)) (table k) (targetWord k) hd.read=word15 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass15 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 0 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 1 5 ≠ true) contra)
  · intro _;exact literal156
  · intro contra;exact False.elim ((by decide +kernel : pass15 1 6 ≠ true) contra)
  · intro _;exact literal157
  · intro contra;exact False.elim ((by decide +kernel : pass15 1 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 0 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 1 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 0 9 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass15 1 9 ≠ true) contra)
def word16 : Fin 10→Nat := ![0,0,32768,32768,0,0,32,32,0,32]
theorem numericPart16 (a : Fin 10) (k : Fin 2) : pass16 k a=true →
    pulledWord (hd.source (column16 a)) (table k) (targetWord k) hd.read=word16 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass16 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass16 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass16 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass16 1 1 ≠ true) contra)
  · intro _;exact literal162
  · intro contra;exact False.elim ((by decide +kernel : pass16 1 2 ≠ true) contra)
  · intro _;exact literal163
  · intro contra;exact False.elim ((by decide +kernel : pass16 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass16 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass16 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass16 0 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass16 1 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass16 0 6 ≠ true) contra)
  · intro _;exact literal166
  · intro contra;exact False.elim ((by decide +kernel : pass16 0 7 ≠ true) contra)
  · intro _;exact literal167
  · intro contra;exact False.elim ((by decide +kernel : pass16 0 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass16 1 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass16 0 9 ≠ true) contra)
  · intro _;exact literal169
def word17 : Fin 10→Nat := ![32,0,0,0,0,0,32768,32768,0,0]
theorem numericPart17 (a : Fin 10) (k : Fin 2) : pass17 k a=true →
    pulledWord (hd.source (column17 a)) (table k) (targetWord k) hd.read=word17 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass17 0 0 ≠ true) contra)
  · intro _;exact literal170
  · intro contra;exact False.elim ((by decide +kernel : pass17 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 0 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 1 5 ≠ true) contra)
  · intro _;exact literal176
  · intro contra;exact False.elim ((by decide +kernel : pass17 1 6 ≠ true) contra)
  · intro _;exact literal177
  · intro contra;exact False.elim ((by decide +kernel : pass17 1 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 0 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 1 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 0 9 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass17 1 9 ≠ true) contra)
def word18 : Fin 10→Nat := ![0,0,32768,32768,32,32,32,0,0,32]
theorem numericPart18 (a : Fin 10) (k : Fin 2) : pass18 k a=true →
    pulledWord (hd.source (column18 a)) (table k) (targetWord k) hd.read=word18 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass18 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass18 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass18 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass18 1 1 ≠ true) contra)
  · intro _;exact literal182
  · intro contra;exact False.elim ((by decide +kernel : pass18 1 2 ≠ true) contra)
  · intro _;exact literal183
  · intro contra;exact False.elim ((by decide +kernel : pass18 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass18 0 4 ≠ true) contra)
  · intro _;exact literal184
  · intro contra;exact False.elim ((by decide +kernel : pass18 0 5 ≠ true) contra)
  · intro _;exact literal185
  · intro contra;exact False.elim ((by decide +kernel : pass18 0 6 ≠ true) contra)
  · intro _;exact literal186
  · intro contra;exact False.elim ((by decide +kernel : pass18 0 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass18 1 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass18 0 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass18 1 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass18 0 9 ≠ true) contra)
  · intro _;exact literal189
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H09
