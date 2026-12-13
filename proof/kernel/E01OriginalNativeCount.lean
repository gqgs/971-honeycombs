import E01OriginalBatchRegion

namespace SquareHex.E01Mass.Centered.Seams.Packed.Numeric
open Set Census.Geometry SquareHex.MixedMoves SquareHex.MixedMoves.Marked SquareHex.KleinNearest
noncomputable section

abbrev batchValid (w : Fin 14) := (MixedBatch73M0S01Cols.firstRanks (batchIndex w)).1
abbrev OriginalFlag (w : Fin 14) := FlagLabel (batch w) 0 (batchValid w)

def batchBodiesAt (w : Fin 14) (x : OriginalFlag w) :=
  flat '' groupedBody (erased (batch w) (originalWord w)) x

theorem original_region_eq (w : Fin 14) (x : OriginalFlag w) :
    batchBodiesAt w x=flat '' ((representation.motion x.val.2).toEquiv '' reachedUnion w x.val.1) :=
  original_batch_region w (batchValid w) x

/-- Lift the original flat native bodies to the open Klein ball on which
ambient motions act. No choice of constituent solid or flag is part of an
element of this family. -/
def archiveFamily (w : Fin 14) : Set (Set Point) :=
  range (fun x : OriginalFlag w=>flat ⁻¹' batchBodiesAt w x)

theorem archive_family_eq (w : Fin 14) : archiveFamily w=nativeFamily w 0 := by
  have pull (B : Set Point) : flat ⁻¹' (flat '' B)=B := by
    ext p;constructor
    · rintro ⟨q,hq,h⟩;exact flat_inj h ▸ hq
    · intro hp;exact mem_image_of_mem _ hp
  have literal : archiveFamily w=groupFamily (batch w) 0 (batchValid w) (erased (batch w) (originalWord w)) := by
    simp only [archiveFamily,batchBodiesAt,pull,groupFamily]
  have changeTable {T : Table (Fin 44)} {m : Fin 44→Bool} (ok : Valid true T)
      (h : T=table w) (e : m=mark w) : groupFamily T 0 ok m=nativeFamily w 0 := by
    subst T;subst m;exact family_eq w
  exact literal.trans (changeTable (batchValid w) (actual_table w) (actual_erasure w))

def archiveEquivalent (w v : Fin 14) : Prop :=
  ∃ g : Motion,(fun B : Set Point=>g.toEquiv '' B) '' archiveFamily w=archiveFamily v

theorem archive_iff (w v : Fin 14) : archiveEquivalent w v ↔ Language.NativeEquivalent w v := by
  unfold archiveEquivalent Language.NativeEquivalent
  rw [archive_family_eq,archive_family_eq]

def archiveSetoid : Setoid (Fin 14) where
  r:=archiveEquivalent
  iseqv:=⟨fun w=>(archive_iff w w).mpr (nativeSetoid.iseqv.refl w),
    fun e=>(archive_iff ..).mpr (nativeSetoid.iseqv.symm ((archive_iff ..).mp e)),
    fun e f=>(archive_iff ..).mpr (nativeSetoid.iseqv.trans ((archive_iff ..).mp e) ((archive_iff ..).mp f))⟩

/-- Count for the original batch tables, original facet words, and original
closed physical bodies in flat coordinates, converted to the ambient ball. -/
theorem four_original_native_classes : Nat.card (Quotient archiveSetoid)=4 := by
  have equal : archiveSetoid=nativeSetoid := by ext a b;exact archive_iff a b
  rw [equal];exact four_native_classes

open Classical in
def multipleRoots : Finset (Fin 14 × Fin 44) := Finset.univ.filter (fun p=>
  ∃ A∈reachedAtoms p.1 p.2,A≠body (atFlag (start p.1 p.2)).vertices)

set_option maxRecDepth 8192 in
theorem exactly_120_multiple : multipleRoots.card=120 := by
  classical
  have comp : multipleRoots=((Finset.univ : Finset (Fin 14 × Fin 44)).filter (fun p=>single p.1 p.2))ᶜ := by
    ext p
    simp only [multipleRoots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,multiple_iff]
    cases single p.1 p.2 <;> decide
  rw [comp,Finset.card_compl,singleton_roots,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

end
end SquareHex.E01Mass.Centered.Seams.Packed.Numeric
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.Numeric.original_region_eq
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.Numeric.archive_family_eq
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.Numeric.archive_iff
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.Numeric.four_original_native_classes
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.Numeric.exactly_120_multiple
