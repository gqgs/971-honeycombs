import NativeE15Classify
import NativeE15Lists
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open SquareHex.ReaderMasks
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 60000

def JoinOK (u : U) (k : K) := mixMask u k ^^^ (2^53373-1)=badMask u k
instance (u : U) (k : K) : Decidable (JoinOK u k) := by unfold JoinOK;infer_instance

theorem join00 : JoinOK 0 0 := by decide +kernel
theorem join01 : JoinOK 1 0 := by decide +kernel
theorem join02 : JoinOK 2 0 := by decide +kernel
theorem join10 : JoinOK 0 1 := by decide +kernel
theorem join11 : JoinOK 1 1 := by decide +kernel
theorem join12 : JoinOK 2 1 := by decide +kernel

theorem joined (u : U) (k : K) : JoinOK u k := by
  fin_cases k <;> fin_cases u
  exact join00
  exact join01
  exact join02
  exact join10
  exact join11
  exact join12

theorem member_iff (g : G) (j : J) : (memberMask g).testBit j.val=true ↔ j∈groups g := by
  rw [memberMask,bit_union]
  constructor
  · rintro ⟨a,h,v⟩
    have eq : a=j := Fin.ext (of_decide_eq_true (Nat.testBit_two_pow ▸ v))
    exact eq ▸ h
  · intro h
    exact ⟨j,h,by simp⟩

theorem only_group {g h : G} {j : J} (a : j∈groups g) (b : j∈groups h) : g=h :=
  unique_bit (bits:=memberMask) (xs:=List.finRange 8) (j:=j.val) disjoint (List.mem_finRange _) (List.mem_finRange _)
    ((member_iff ..).mpr a) ((member_iff ..).mpr b)

theorem indexed (j : J) (u : U) (k : K) : yes j u k=true ↔ ∃ g,j∈groups g ∧ containsRoot g u k=true := by
  have eq : (badMask u k).testBit j.val= !((mixMask u k).testBit j.val) := by
    rw [←show mixMask u k ^^^ (2^53373-1)=badMask u k from joined u k,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
    simp [j.isLt]
  rw [yes,eq,Bool.not_not,mixMask,bit_union]
  simp only [List.mem_filter,List.mem_finRange,true_and,member_iff]
  exact exists_congr (fun _=>and_comm)

def labelK (g : G) : K := if g.val<4 then 0 else 1
def degree (g : G) : Nat := if g.val%4=3 then 3 else 1
def labelU (g : G) (a : Fin (degree g)) : U := if g.val%4=3 then Fin.ofNat 3 a.val else Fin.ofNat 3 (g.val%4)
theorem labels : ∀ g u k,containsRoot g u k=true ↔ k=labelK g ∧ ∃ a,labelU g a=u := by decide +kernel
theorem slot_unique (g : G) : Function.Injective (labelU g) := by
  fin_cases g <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

abbrev Setting := Σ g : G, {j : J // j∈groups g} × Fin (degree g)
def row (s : Setting) : J := s.2.1.1
def target (s : Setting) : K := labelK s.1
def root (s : Setting) : U := labelU s.1 s.2.2
theorem positive (s : Setting) : yes (row s) (root s) (target s)=true :=
  (indexed ..).mpr ⟨s.1,s.2.1.2,(labels ..).mpr ⟨rfl,_,rfl⟩⟩

theorem exhaust {j u k} (h : yes j u k=true) : ∃ s : Setting,row s=j ∧ root s=u ∧ target s=k := by
  obtain ⟨g,hg,hc⟩:=(indexed ..).mp h
  obtain ⟨rfl,a,ha⟩:=(labels ..).mp hc
  exact ⟨⟨g,⟨j,hg⟩,a⟩,rfl,ha,rfl⟩

theorem group_card (g : G) : Nat.card {j : J // j∈groups g}=sizes g := by
  classical
  have e : {j : J // j∈groups g} ≃ ↥((groups g).toFinset) :=
    Equiv.subtypeEquivRight (fun j=>List.mem_toFinset.symm)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup (unique_rows _),lengths]

theorem setting_count : Nat.card Setting=5516 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_prod,group_card,Nat.card_fin]
  decide +kernel

theorem represented_rows : Nat.card (Σ g : G,{j : J // j∈groups g})=5356 := by
  rw [Nat.card_sigma]
  simp only [group_card]
  decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.indexed
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.exhaust
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.setting_count
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.represented_rows
