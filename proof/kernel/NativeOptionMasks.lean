import Mathlib.Data.Fin.Basic
namespace SquareHex.ReaderMasks
variable {α : Type*}
def union (bits : α→Nat) : List α→Nat
  | [] => 0
  | a::xs => bits a ||| union bits xs

theorem bit_union (bits : α→Nat) (xs : List α) (j : Nat) :
    (union bits xs).testBit j=true ↔ ∃ a,a∈xs ∧ (bits a).testBit j=true := by
  induction xs with
  | nil => simp [union]
  | cons a xs ih => simp [union,ih,or_and_right,exists_or]

def separate (bits : α→Nat) : List α→Bool
  | [] => true
  | a::xs => decide (bits a &&& union bits xs=0) && separate bits xs

theorem unique_bit {bits : α→Nat} {xs : List α} (ok : separate bits xs=true)
    {j} {a b : α} (ha : a∈xs) (hb : b∈xs) (va : (bits a).testBit j=true)
    (vb : (bits b).testBit j=true) : a=b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have ht : decide (bits x &&& union bits xs=0)=true ∧ separate bits xs=true := by simpa [separate] using ok
    obtain ⟨h,t⟩:=ht
    have dis := of_decide_eq_true h
    have cut (vx : (bits x).testBit j=true) {y} (hy : y∈xs) (vy : (bits y).testBit j=true) : False := by
      have hv := (bit_union bits xs j).mpr ⟨y,hy,vy⟩
      have eq := congrArg (fun n : Nat=>n.testBit j) dis
      simp [Nat.testBit_and,vx,hv] at eq
    rcases List.mem_cons.mp ha with rfl|hax <;> rcases List.mem_cons.mp hb with rfl|hbx
    · rfl
    · exact (cut va hbx vb).elim
    · exact (cut vb hax va).elim
    · exact ih t hax hbx

theorem exactly_one {bits : α→Nat} {xs : List α} {n} (cover : union bits xs=2^n-1)
    (sep : separate bits xs=true) (j : Fin n) : ∃! a,a∈xs ∧ (bits a).testBit j.val=true := by
  have bit : (union bits xs).testBit j.val=true := by rw [cover,Nat.testBit_two_pow_sub_one];exact decide_eq_true j.isLt
  obtain ⟨a,ha,va⟩:=(bit_union _ _ _).mp bit
  exact ⟨a,⟨ha,va⟩,fun b h=>unique_bit sep h.1 ha h.2 va⟩
end SquareHex.ReaderMasks
#print axioms SquareHex.ReaderMasks.exactly_one
