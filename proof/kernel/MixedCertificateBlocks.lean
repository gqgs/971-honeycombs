import Mathlib.Data.Fin.Basic

namespace SquareHex.MixedMoves

/-- Check a bounded family in blocks. The final partial block is guarded by
its actual index bound. -/
def block {n : ℕ} (P : Fin n → Prop) (b : ℕ) :=
  ∀ a : Fin 4, ∀ h : 4*b+a.val<n, P ⟨_,h⟩

instance {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (b : ℕ) : Decidable (block P b) :=
  inferInstanceAs (Decidable (∀ a : Fin 4, ∀ h : 4*b+a.val<n, P ⟨_,h⟩))

theorem from_blocks {n k : ℕ} (P : Fin n → Prop) (bound : n≤4*k)
    (h : ∀ b : Fin k, block P b.val) : ∀ t, P t := by
  intro t
  let b : Fin k := ⟨t.val/4,by have := t.isLt; omega⟩
  let a : Fin 4 := ⟨t.val%4,Nat.mod_lt _ (by decide)⟩
  have eq : 4*b.val+a.val=t.val := Nat.div_add_mod _ _
  have atT := h b a (eq.symm ▸ t.isLt)
  exact (show (⟨4*b.val+a.val,_⟩ : Fin n)=t from Fin.ext eq) ▸ atT

end SquareHex.MixedMoves
