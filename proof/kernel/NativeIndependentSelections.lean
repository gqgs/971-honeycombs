import NativeDisjointPieceAssembly
namespace SquareHex.NativeBank
variable {J : Type}
def independentLists (apart : J→J→Bool) : List J→List (List J)
  | []=>[[]]
  | j::rest=>
    let tails:=independentLists apart rest
    tails ++ (tails.filter (fun kept=>kept.all (apart j))).map (j :: ·)
theorem filtered_mem {q : J→Bool} {apart : J→J→Bool}
    (h : ∀ j k,j≠k → q j=true → q k=true → apart j k=true)
    (items : List J) (nd : items.Nodup) : items.filter q ∈ independentLists apart items := by
  induction items with
  | nil=>simp [independentLists]
  | cons j js ih=>
    obtain ⟨fresh,tail⟩:=List.nodup_cons.mp nd
    have sub:=ih tail
    cases hj : q j with
    | false=>simp [hj,independentLists,sub]
    | true=>
      have good : (js.filter q).all (apart j)=true := by
        apply List.all_eq_true.mpr;intro k hk
        have pair:=List.mem_filter.mp hk
        exact h j k (fun e=>fresh (e ▸ pair.1)) hj pair.2
      have pass : js.filter q ∈ (independentLists apart js).filter (fun x=>x.all (apart j)) := List.mem_filter.mpr ⟨sub,good⟩
      simp only [List.filter_cons,hj,if_true,independentLists,List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨js.filter q,pass,rfl⟩)
open SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
def bits {n : Nat} (js : List (Fin n)) := Packing.wordUnion (fun _=>true) (fun j=>2^j.val) js
theorem bits_mem {n : Nat} (js : List (Fin n)) (j : Fin n) : (bits js).testBit j.val=true ↔ j∈js := by
  rw [bits,Packing.union_bit]
  simp only [true_and,Nat.testBit_two_pow,decide_eq_true_eq,Fin.val_inj]
  aesop
end SquareHex.NativeBank
#print axioms SquareHex.NativeBank.filtered_mem
#print axioms SquareHex.NativeBank.bits_mem
