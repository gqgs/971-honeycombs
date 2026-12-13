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
def word0 : Fin 10→Nat := ![0,0,0,0,0,0,0,0,32768,32768]
theorem numericPart0 (a : Fin 10) (k : Fin 2) : pass0 k a=true →
    pulledWord (hd.source (column0 a)) (table k) (targetWord k) hd.read=word0 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass0 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 0 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 1 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 0 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 1 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 0 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass0 1 7 ≠ true) contra)
  · intro _;exact literal8
  · intro contra;exact False.elim ((by decide +kernel : pass0 1 8 ≠ true) contra)
  · intro _;exact literal9
  · intro contra;exact False.elim ((by decide +kernel : pass0 1 9 ≠ true) contra)
def word1 : Fin 10→Nat := ![131072,131072,0,0,2097184,0,0,0,4194368,131104]
theorem numericPart1 (a : Fin 10) (k : Fin 2) : pass1 k a=true →
    pulledWord (hd.source (column1 a)) (table k) (targetWord k) hd.read=word1 a := by
  fin_cases a <;> fin_cases k
  · intro _;exact literal10
  · intro contra;exact False.elim ((by decide +kernel : pass1 1 0 ≠ true) contra)
  · intro _;exact literal11
  · intro contra;exact False.elim ((by decide +kernel : pass1 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass1 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass1 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass1 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass1 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass1 0 4 ≠ true) contra)
  · intro _;exact literal14
  · intro contra;exact False.elim ((by decide +kernel : pass1 0 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass1 1 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass1 0 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass1 1 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass1 0 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass1 1 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass1 0 8 ≠ true) contra)
  · intro _;exact literal18
  · intro contra;exact False.elim ((by decide +kernel : pass1 0 9 ≠ true) contra)
  · intro _;exact literal19
def word2 : Fin 10→Nat := ![262208,1048608,0,0,0,2097216,65568,131136,0,0]
theorem numericPart2 (a : Fin 10) (k : Fin 2) : pass2 k a=true →
    pulledWord (hd.source (column2 a)) (table k) (targetWord k) hd.read=word2 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass2 0 0 ≠ true) contra)
  · intro _;exact literal20
  · intro contra;exact False.elim ((by decide +kernel : pass2 0 1 ≠ true) contra)
  · intro _;exact literal21
  · intro contra;exact False.elim ((by decide +kernel : pass2 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass2 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass2 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass2 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass2 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass2 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass2 0 5 ≠ true) contra)
  · intro _;exact literal25
  · intro contra;exact False.elim ((by decide +kernel : pass2 0 6 ≠ true) contra)
  · intro _;exact literal26
  · intro contra;exact False.elim ((by decide +kernel : pass2 0 7 ≠ true) contra)
  · intro _;exact literal27
  · intro contra;exact False.elim ((by decide +kernel : pass2 0 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass2 1 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass2 0 9 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass2 1 9 ≠ true) contra)
def word3 : Fin 10→Nat := ![0,0,0,0,0,0,0,0,0,0]
theorem numericPart3 (a : Fin 10) (k : Fin 2) : pass3 k a=true →
    pulledWord (hd.source (column3 a)) (table k) (targetWord k) hd.read=word3 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass3 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 1 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 0 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 1 4 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 0 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 1 5 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 0 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 1 6 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 0 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 1 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 0 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 1 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 0 9 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass3 1 9 ≠ true) contra)
def word4 : Fin 10→Nat := ![0,0,0,0,32768,32768,131072,131072,0,0]
theorem numericPart4 (a : Fin 10) (k : Fin 2) : pass4 k a=true →
    pulledWord (hd.source (column4 a)) (table k) (targetWord k) hd.read=word4 a := by
  fin_cases a <;> fin_cases k
  · intro contra;exact False.elim ((by decide +kernel : pass4 0 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass4 1 0 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass4 0 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass4 1 1 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass4 0 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass4 1 2 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass4 0 3 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass4 1 3 ≠ true) contra)
  · intro _;exact literal44
  · intro contra;exact False.elim ((by decide +kernel : pass4 1 4 ≠ true) contra)
  · intro _;exact literal45
  · intro contra;exact False.elim ((by decide +kernel : pass4 1 5 ≠ true) contra)
  · intro _;exact literal46
  · intro contra;exact False.elim ((by decide +kernel : pass4 1 6 ≠ true) contra)
  · intro _;exact literal47
  · intro contra;exact False.elim ((by decide +kernel : pass4 1 7 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass4 0 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass4 1 8 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass4 0 9 ≠ true) contra)
  · intro contra;exact False.elim ((by decide +kernel : pass4 1 9 ≠ true) contra)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H10
