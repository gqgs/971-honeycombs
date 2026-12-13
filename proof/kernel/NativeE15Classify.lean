import NativeE15Options
import NativeE15Header
import NativeE15Score00
import NativeE15Score01
import NativeE15Score02
import NativeE15Score10
import NativeE15Score11
import NativeE15Score12
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open SquareHex.ReaderMasks _root_.Census _root_.Census.Geometry Canonical PairSearch Internal
open Canonical.ConvexRegions.EndpointMarks SquareHex.EndpointOrbits SquareHex.KleinNearest
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem certificates (u : U) (k : K) : localOK u k=true ∧ witnessOK u k=true := by
  fin_cases k <;> fin_cases u
  exact cert00
  exact cert01
  exact cert02
  exact cert10
  exact cert11
  exact cert12

def badMask (u : U) (k : K) := union bits ((List.finRange 210).filter fun o=> !(good u k o))
def yes (j : J) (u : U) (k : K) := !(badMask u k).testBit j.val

theorem yes_iff (j : J) (u : U) (k : K) : yes j u k=true ↔ ∀ o,active j o=true → good u k o=true := by
  have reject : (badMask u k).testBit j.val=true ↔ ∃ o,good u k o=false ∧ active j o=true := by
    rw [badMask,bit_union]
    simp only [List.mem_filter,List.mem_finRange,true_and,Bool.not_eq_true',active]
  simp only [yes,Bool.not_eq_true']
  constructor
  · intro h o active
    by_contra hg
    have bad:=reject.mpr ⟨o,Bool.eq_false_iff.mpr hg,active⟩
    rw [h] at bad
    contradiction
  · intro h
    cases hv : (badMask u k).testBit j.val with
    | false=>rfl
    | true=>
      obtain ⟨o,hg,on⟩:=reject.mp hv
      rw [h o on] at hg
      contradiction

theorem compatible (j : J) (u : U) (k : K) : (hd u).Compatible (z j) k ↔ yes j u k=true := by
  rw [yes_iff]
  constructor
  · intro h o on
    have hw:=List.all_eq_true.mp (certificates u k).2 o (List.mem_finRange _)
    let a:=witness k u o
    by_cases hg : good u k o=true
    · exact hg
    · have bad : o∈ids (block a) ∧ edge u k a o=false := by simpa [a,hg] using hw
      have eq:=opt_eq bad.1 on
      have step : edge u k a o=true := by
        apply decide_eq_true
        have v:=h a
        change rd u (dst (opt j a) a)=(hd u).zeroImage k a at v
        rwa [eq] at v
      rw [step] at bad
      exact (Bool.noConfusion bad.2)
  · intro h a
    have all:=List.all_eq_true.mp (certificates u k).1 a (List.mem_finRange _)
    have step:=List.all_eq_true.mp all (opt j a) (picked j a).1
    have ok:=h _ (picked j a).2
    have edgeOK : edge u k a (opt j a)=true := by simpa [ok] using step
    exact of_decide_eq_true edgeOK

theorem involution (j : J) (a : S) (r : I4) : (T (z j)).next ((T (z j)).next a r) r=a := by
  have h:=shared 0 0 a
  fin_cases r
  · exact z_involution j a
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2

def wordAt (j : J) (u : U) (k : K) := pulledWord (T (z j)) (table k) (targetWord k) (rd u)

theorem realization (j : J) (u : U) (k : K) (h : yes j u k=true) (s : S) :
    ∃ v : Valid true (T (z j)),
      PhysicalTiling (length true) (region (s:=s) (ok:=v) (erased (T (z j)) (wordAt j u k))) ∧
      ProperMaps (familyAt k 0) (groupFamily (T (z j)) s v (erased (T (z j)) (wordAt j u k))) ∧
      allRecovered (groupFamily (T (z j)) s v (erased (T (z j)) (wordAt j u k)))=
        modelFamily (table k) (rd u s) (valid k) :=
  realization_of_map k ((hd u).map_of_compatible (shared _) ((compatible ..).mpr h)) (involution j) s
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.compatible
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.realization
