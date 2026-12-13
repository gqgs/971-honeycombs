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
def word10 : Fin 10→Nat := ![32768,32768,0,0,0,0,0,0,32768,131072]
theorem numericPart10 (a : Fin 10) (k : Fin 2) : pass10 k a=true →
    pulledWord (hd.source (column10 a)) (table k) (targetWord k) hd.read=word10 a := by
  fin_cases a <;> fin_cases k
  · intro _;exact literal100
  · intro contra;exact False.elim ((by decide +kernel : pass10 1 0 ≠ true) contra)
  · intro _;exact literal101
  · intro contra;exact False.elim ((by decide +kernel : pass10 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass10 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass10 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass10 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass10 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass10 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass10 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass10 0 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass10 1 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass10 0 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass10 1 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass10 0 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass10 1 7 ≠ true) contra)
  · intro _;exact literal108
  · intro contra;exact False.elim ((by decide +kernel : pass10 1 8 ≠ true) contra)
  · intro _;exact literal109
  · intro contra;exact False.elim ((by decide +kernel : pass10 1 9 ≠ true) contra)
def word11 : Fin 10→Nat := ![0,0,0,0,32768,131072,0,0,0,0]
theorem numericPart11 (a : Fin 10) (k : Fin 2) : pass11 k a=true →
    pulledWord (hd.source (column11 a)) (table k) (targetWord k) hd.read=word11 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass11 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 1 3 ≠ true) contra)
  · intro _;exact literal114
  · intro contra;exact False.elim ((by decide +kernel : pass11 1 4 ≠ true) contra)
  · intro _;exact literal115
  · intro contra;exact False.elim ((by decide +kernel : pass11 1 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 0 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 1 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 0 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 1 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 0 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 1 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 0 9 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass11 1 9 ≠ true) contra)
def word12 : Fin 10→Nat := ![0,0,0,0,0,0,0,0,32768,131072]
theorem numericPart12 (a : Fin 10) (k : Fin 2) : pass12 k a=true →
    pulledWord (hd.source (column12 a)) (table k) (targetWord k) hd.read=word12 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass12 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 0 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 1 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 0 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 1 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 0 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass12 1 7 ≠ true) contra)
  · intro _;exact literal128
  · intro contra;exact False.elim ((by decide +kernel : pass12 1 8 ≠ true) contra)
  · intro _;exact literal129
  · intro contra;exact False.elim ((by decide +kernel : pass12 1 9 ≠ true) contra)
def word13 : Fin 10→Nat := ![0,0,0,0,32768,131072,32,32,32,0]
theorem numericPart13 (a : Fin 10) (k : Fin 2) : pass13 k a=true →
    pulledWord (hd.source (column13 a)) (table k) (targetWord k) hd.read=word13 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass13 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass13 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass13 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass13 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass13 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass13 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass13 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass13 1 3 ≠ true) contra)
  · intro _;exact literal134
  · intro contra;exact False.elim ((by decide +kernel : pass13 1 4 ≠ true) contra)
  · intro _;exact literal135
  · intro contra;exact False.elim ((by decide +kernel : pass13 1 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass13 0 6 ≠ true) contra)
  · intro _;exact literal136
  · intro contra;exact False.elim ((by decide +kernel : pass13 0 7 ≠ true) contra)
  · intro _;exact literal137
  · intro contra;exact False.elim ((by decide +kernel : pass13 0 8 ≠ true) contra)
  · intro _;exact literal138
  · intro contra;exact False.elim ((by decide +kernel : pass13 0 9 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass13 1 9 ≠ true) contra)
def word14 : Fin 10→Nat := ![0,32,32,32,0,32,32,0,0,0]
theorem numericPart14 (a : Fin 10) (k : Fin 2) : pass14 k a=true →
    pulledWord (hd.source (column14 a)) (table k) (targetWord k) hd.read=word14 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass14 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass14 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass14 0 1 ≠ true) contra)
  · intro _;exact literal141
  · intro contra;exact False.elim ((by decide +kernel : pass14 0 2 ≠ true) contra)
  · intro _;exact literal142
  · intro contra;exact False.elim ((by decide +kernel : pass14 0 3 ≠ true) contra)
  · intro _;exact literal143
  · intro contra;exact False.elim ((by decide +kernel : pass14 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass14 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass14 0 5 ≠ true) contra)
  · intro _;exact literal145
  · intro contra;exact False.elim ((by decide +kernel : pass14 0 6 ≠ true) contra)
  · intro _;exact literal146
  · intro contra;exact False.elim ((by decide +kernel : pass14 0 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass14 1 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass14 0 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass14 1 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass14 0 9 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass14 1 9 ≠ true) contra)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H09
