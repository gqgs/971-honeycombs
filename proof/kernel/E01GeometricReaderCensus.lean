import E01JoinedPhysicalTilings

namespace SquareHex.MixedMoves.Marked.NativeWalls.E01
open Set Census.Geometry Canonical
noncomputable section

theorem literal_realizations_and_count :
    (∀ i, PhysicalTiling (length true) (bodiesAt i)) ∧ Nat.card (Quotient literalSetoid)=4 :=
  ⟨physical_tilings,four_literal_classes⟩

theorem twenty_physical_tilings (i : Fin 20) : PhysicalTiling (length true) (ZeroReaderRows.flatBodies i) :=
  (ZeroReaderRows.physical_tiling_transfer i).mpr (physical_tilings 0)

theorem every_reader_realized (P : ReaderFamilies.Record) :
    ∃ i : Fin 14, PhysicalTiling (length true) (bodiesAt i) ∧
      ∃ g : GroupOfMotions, push g P.family = bodyFamily (bodiesAt i) :=
  ⟨P.row,physical_tilings P.row,ReaderFamilies.align P.valid P.readerProof⟩

abbrev Sample := Fin 14 ⊕ Fin 20

def sampleFamily : Sample → Set (Set Point) :=
  Sum.elim (fun i => bodyFamily (bodiesAt i)) ZeroReaderRows.families

def referenceRow : Sample → Fin 14 := Sum.elim id (fun _=>0)

theorem sample_equal (k : Sample) : sampleFamily k=bodyFamily (bodiesAt (referenceRow k)) := by
  cases k with
  | inl _ => rfl
  | inr i => exact ZeroReaderRows.all_twenty_equal i

theorem sample_ambient_iff (j k : Sample) :
    (∃ g : GroupOfMotions, push g (sampleFamily j)=sampleFamily k) ↔
      SquareHex.E01Mass.Centered.Seams.Language.label (referenceRow j) =
      SquareHex.E01Mass.Centered.Seams.Language.label (referenceRow k) := by
  rw [sample_equal,sample_equal]
  exact literal_congruent_iff ..

def sampleSetoid : Setoid Sample where
  r j k := ∃ g : GroupOfMotions, push g (sampleFamily j)=sampleFamily k
  iseqv := ⟨fun j=>(sample_ambient_iff j j).mpr rfl,
    fun h=>(sample_ambient_iff ..).mpr ((sample_ambient_iff ..).mp h).symm,
    fun h k=>(sample_ambient_iff ..).mpr (((sample_ambient_iff ..).mp h).trans ((sample_ambient_iff ..).mp k))⟩

theorem thirty_four_realized_four_classes :
    (∀ k : Sample, ∃ i : Fin 14, PhysicalTiling (length true) (bodiesAt i) ∧
        sampleFamily k = bodyFamily (bodiesAt i)) ∧ Nat.card Sample = 34 ∧
      Nat.card (Quotient sampleSetoid) = 4 := by
  refine ⟨fun k=>⟨referenceRow k,physical_tilings _,sample_equal k⟩,by simp [Sample],?_⟩
  let label := SquareHex.E01Mass.Centered.Seams.Language.label
  let f : Quotient sampleSetoid → Fin 4 :=
    Quotient.lift (fun k : Sample=>label (referenceRow k)) (fun a b h=>(sample_ambient_iff a b).mp h)
  have inj : Function.Injective f := by
    intro a b
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        exact fun h=>Quotient.sound ((sample_ambient_iff a b).mpr h)
  have surj : Function.Surjective f := by
    intro i
    refine ⟨Quotient.mk _ (Sum.inl ((![0,2,7,10] : Fin 4 → Fin 14) i)),?_⟩
    change SquareHex.E01Mass.Centered.Seams.Language.label ((![0,2,7,10] : Fin 4 → Fin 14) i)=i
    fin_cases i <;> decide +kernel
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).trans (Nat.card_fin _)

end
end SquareHex.MixedMoves.Marked.NativeWalls.E01
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.literal_realizations_and_count
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.twenty_physical_tilings
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.every_reader_realized
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.sample_ambient_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.thirty_four_realized_four_classes
