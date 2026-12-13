import E01NativeClassCount
namespace SquareHex.E01Mass.Centered.Seams.Packed
open Set Census.Geometry SquareHex.MixedMoves SquareHex.MixedMoves.Marked SquareHex.MixedMoves.Internal SquareHex.KleinNearest
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- These tables and mark functions are the literal data definitions from the
fourteen SHA-256-authenticated original wall certificates. -/
def table : Fin 14→Table (Fin 44) := ![E01RowData00.tab,E01RowData01.tab,E01RowData02.tab,E01RowData03.tab,E01RowData04.tab,E01RowData05.tab,E01RowData06.tab,E01RowData07.tab,E01RowData08.tab,E01RowData09.tab,E01RowData10.tab,E01RowData11.tab,E01RowData12.tab,E01RowData13.tab]
def mark : Fin 14→Fin 44→Bool := ![E01RowData00.mark,E01RowData01.mark,E01RowData02.mark,E01RowData03.mark,E01RowData04.mark,E01RowData05.mark,E01RowData06.mark,E01RowData07.mark,E01RowData08.mark,E01RowData09.mark,E01RowData10.mark,E01RowData11.mark,E01RowData12.mark,E01RowData13.mark]
theorem data_binding (w : Fin 14) : rowTable w=table w ∧ ownerBit w=mark w := by
  fin_cases w
  · exact ⟨E01RowData00.table_eq,E01RowData00.mark_eq⟩
  · exact ⟨E01RowData01.table_eq,E01RowData01.mark_eq⟩
  · exact ⟨E01RowData02.table_eq,E01RowData02.mark_eq⟩
  · exact ⟨E01RowData03.table_eq,E01RowData03.mark_eq⟩
  · exact ⟨E01RowData04.table_eq,E01RowData04.mark_eq⟩
  · exact ⟨E01RowData05.table_eq,E01RowData05.mark_eq⟩
  · exact ⟨E01RowData06.table_eq,E01RowData06.mark_eq⟩
  · exact ⟨E01RowData07.table_eq,E01RowData07.mark_eq⟩
  · exact ⟨E01RowData08.table_eq,E01RowData08.mark_eq⟩
  · exact ⟨E01RowData09.table_eq,E01RowData09.mark_eq⟩
  · exact ⟨E01RowData10.table_eq,E01RowData10.mark_eq⟩
  · exact ⟨E01RowData11.table_eq,E01RowData11.mark_eq⟩
  · exact ⟨E01RowData12.table_eq,E01RowData12.mark_eq⟩
  · exact ⟨E01RowData13.table_eq,E01RowData13.mark_eq⟩

theorem valid (w : Fin 14) : Valid true (table w) := (data_binding w).1 ▸ row_valid w

/-- A conversion for an external archived presentation. Only the finite
table and mark identifications are inputs. Neither convexity, a physical
identification, rank-deleted packets nor an initial motion is an input. -/
theorem region_of_binding {w : Fin 14} {T : Table (Fin 44)} {m : Fin 44→Bool} {s : Fin 44}
    (ok : Valid true T) (Tmatch : T=table w) (mmatch : m=mark w)
    (x : FlagLabel T s ok) :
    flat '' groupedBody m x=flat '' ((representation.motion x.val.2).toEquiv '' reachedUnion w x.val.1) := by
  have ht : T=rowTable w:=Tmatch.trans (data_binding w).1.symm
  have hm : m=ownerBit w:=mmatch.trans (data_binding w).2.symm
  clear Tmatch mmatch
  subst T;subst m;exact registered_region x

abbrev Flags (w : Fin 14) := FlagLabel (table w) 0 (valid w)
def bodyAt (w : Fin 14) (x : Flags w) := flat '' groupedBody (mark w) x

theorem original_region (w : Fin 14) (x : Flags w) :
    bodyAt w x=flat '' ((representation.motion x.val.2).toEquiv '' reachedUnion w x.val.1) :=
  region_of_binding (valid w) rfl rfl x

def NativeEquivalent (w v : Fin 14) :=
  ∃ g : Motion,(fun B : Set Point=>g.toEquiv '' B) '' groupFamily (table w) 0 (valid w) (mark w)=
    groupFamily (table v) 0 (valid v) (mark v)

theorem family_eq (w : Fin 14) :
    groupFamily (table w) 0 (valid w) (mark w)=nativeFamily w 0 := by
  have conv {T : Table (Fin 44)} (ok : Valid true T) {m : Fin 44→Bool}
      (ht : T=rowTable w) (hm : m=ownerBit w) : groupFamily T 0 ok m=nativeFamily w 0 := by
    subst T;subst m;rfl
  exact conv (valid w) (data_binding w).1.symm (data_binding w).2.symm

theorem equivalent_iff (w v : Fin 14) : NativeEquivalent w v ↔ Language.label w=Language.label v := by
  unfold NativeEquivalent
  rw [family_eq,family_eq]
  exact native_iff_label w v

end
end SquareHex.E01Mass.Centered.Seams.Packed
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.data_binding
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.region_of_binding
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.original_region
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.family_eq
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.equivalent_iff
