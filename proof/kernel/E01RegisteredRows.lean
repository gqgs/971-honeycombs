import E01ExactReachedCloud
import MixedQuotientRecords

namespace SquareHex.E01Mass.Centered.Seams
open SquareHex.MixedMoves
noncomputable section

/-- The registered record on the E01 transition data, including its forbidden
rank-three edges. A cluster travels only the ranks selected by `ownerBit`. -/
def rowTable (w : Fin 14) : Table (Fin 44) := ⟨fun a=>tag (atState w a),next w⟩
def ownerBit (w : Fin 14) (a : Fin 44) : Bool := @decide (permits w a 3) (by unfold permits;infer_instance)

private def Good (w : Fin 14) (a : Fin 44) (r : Fin 4) : Prop :=
  let e:=rowLetter w a r
  next w (next w a r) r=a ∧
  rowLetter w (next w a r) r=reverseMove e ∧
  (reads true e).src=(rowTable w).tag a ∧ (reads true e).rank=r ∧
  (reads true e).dst=(rowTable w).tag (next w a r) ∧
  (permits w a r ↔ r≠3 ∨ ownerBit w a=true)
private instance (w a r) : Decidable (Good w a r) := by unfold Good permits;infer_instance
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem good0 : ∀ a r,Good 0 a r := by decide +kernel
private theorem good1 : ∀ a r,Good 1 a r := by decide +kernel
private theorem good2 : ∀ a r,Good 2 a r := by decide +kernel
private theorem good3 : ∀ a r,Good 3 a r := by decide +kernel
private theorem good4 : ∀ a r,Good 4 a r := by decide +kernel
private theorem good5 : ∀ a r,Good 5 a r := by decide +kernel
private theorem good6 : ∀ a r,Good 6 a r := by decide +kernel
private theorem good7 : ∀ a r,Good 7 a r := by decide +kernel
private theorem good8 : ∀ a r,Good 8 a r := by decide +kernel
private theorem good9 : ∀ a r,Good 9 a r := by decide +kernel
private theorem good10 : ∀ a r,Good 10 a r := by decide +kernel
private theorem good11 : ∀ a r,Good 11 a r := by decide +kernel
private theorem good12 : ∀ a r,Good 12 a r := by decide +kernel
private theorem good13 : ∀ a r,Good 13 a r := by decide +kernel
private theorem good : ∀ w a r,Good w a r := by
  intro w;fin_cases w
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
private theorem find_read : ∀ e : Fin 22,
    findCode true (reads true e).src (reads true e).rank (reads true e).dst=e := by decide +kernel

theorem registered_letter (w a r) : MixedMoves.code true (rowTable w) a r=rowLetter w a r := by
  obtain ⟨_,_,s,h,t,_⟩:=good w a r
  unfold MixedMoves.code
  change findCode true ((rowTable w).tag a) r ((rowTable w).tag (next w a r))=_
  have eq:=find_read (rowLetter w a r)
  rwa [s,h,t] at eq

theorem registered_permits (w a r) : permits w a r ↔ r≠3 ∨ ownerBit w a=true :=
  (good w a r).2.2.2.2.2

theorem row_valid (w : Fin 14) : Valid true (rowTable w) := by
  intro a r
  obtain ⟨back,inv,src,rank,dst,_⟩:=good w a r
  change next w (next w a r) r=a ∧ _
  simp only [registered_letter]
  exact ⟨back,src,rank,dst,inv⟩

end
end SquareHex.E01Mass.Centered.Seams
#print axioms SquareHex.E01Mass.Centered.Seams.registered_letter
#print axioms SquareHex.E01Mass.Centered.Seams.registered_permits
#print axioms SquareHex.E01Mass.Centered.Seams.row_valid
