import E01RegisteredRows
namespace SquareHex.E01Mass.Centered.Seams.E01RowData12
open SquareHex.MixedMoves
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def tab : Table (Fin 44) := ⟨(fun i=>Fin.ofNat 4 (((0x3c962583300cc258963c0 : Nat) >>> (2*i.val)) % 4)),fun i r=>Fin.ofNat 44 ((fun i : Nat=>((0xaabac0ae9a81a2a982a679439e8804966a459a4a068e57c79227888636898a164a81f9cb7a090c7dd8cd71e60e75b5cf6dc41065889a6968595da7586147175595965925554d73d451139345529249325140f6db39051c3cd4dd30e21e34b1df2cc12024a4a12884621c93632063241470e51850a61032e70841a80c116900206a04002b : Nat) >>> (6*i)) % 64) (4*i.val+r.val))⟩
def mark (s : Fin 44) := (0 : Nat).testBit s.val
theorem table_eq : rowTable 12=tab := by
  have tags : ∀ a,(rowTable 12).tag a=tab.tag a := by decide +kernel
  have turns : ∀ a r,(rowTable 12).next a r=tab.next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext tags) (funext (fun a=>funext (turns a)))
theorem mark_eq : ownerBit 12=mark := funext ((by decide +kernel) : ∀ a,ownerBit 12 a=mark a)
end
end SquareHex.E01Mass.Centered.Seams.E01RowData12
#print axioms SquareHex.E01Mass.Centered.Seams.E01RowData12.table_eq
#print axioms SquareHex.E01Mass.Centered.Seams.E01RowData12.mark_eq
