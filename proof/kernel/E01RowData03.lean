import E01RegisteredRows
namespace SquareHex.E01Mass.Centered.Seams.E01RowData03
open SquareHex.MixedMoves
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def tab : Table (Fin 44) := ⟨(fun i=>Fin.ofNat 4 (((0x3c962583300cc258963c0 : Nat) >>> (2*i.val)) % 4)),fun i r=>Fin.ofNat 44 ((fun i : Nat=>((0xaabaebae9aaaa2a9a9a679689e8827966a669a4a258e57e49227a38636a28a166181f9e07a091f7dd8de71e61d75b5dc6dc41b6588916968525da7536147145595955925564d73d751139845529949325a40f6d039050f3cd4ce30e20d34b1cc2cc10b24a48a2884491c93482063071470c61850851032c40841830c1142002041040000 : Nat) >>> (6*i)) % 64) (4*i.val+r.val))⟩
def mark (s : Fin 44) := (106300440576 : Nat).testBit s.val
theorem table_eq : rowTable 3=tab := by
  have tags : ∀ a,(rowTable 3).tag a=tab.tag a := by decide +kernel
  have turns : ∀ a r,(rowTable 3).next a r=tab.next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext tags) (funext (fun a=>funext (turns a)))
theorem mark_eq : ownerBit 3=mark := funext ((by decide +kernel) : ∀ a,ownerBit 3 a=mark a)
end
end SquareHex.E01Mass.Centered.Seams.E01RowData03
#print axioms SquareHex.E01Mass.Centered.Seams.E01RowData03.table_eq
#print axioms SquareHex.E01Mass.Centered.Seams.E01RowData03.mark_eq
