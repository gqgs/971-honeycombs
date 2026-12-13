import E04AtomicGeometry

namespace SquareHex.MixedMoves.Marked.NativeWalls.E04
open Set Census Census.Projective Census.Geometry Canonical
open SquareHex.E01Mass.Centered.Seams
noncomputable section

abbrev Settings := Option E01.Sample

def settingFamily : Settings → Set (Set Point)
  | none => family
  | some k => E01.sampleFamily k

def classLabel : Settings → Option (Fin 4)
  | none => none
  | some k => some (Language.label (E01.referenceRow k))

private theorem reverse_transport {B C : Set (Set Point)} {g : GroupOfMotions} (h : push g B=C) :
    push g⁻¹ C=B := by rw [←h,←push_mul,inv_mul_cancel,push_one]

/-- The separation also holds for every finite reader presentation certified by
the four E01 models, with no bound on the number of states in that reader. -/
theorem disjoint_any_reader (R : E01.ReaderFamilies.Record) (g : GroupOfMotions) :
    push g family≠R.family := by
  intro matchFamily
  obtain ⟨i,_,h,align⟩ := E01.every_reader_realized R
  apply disjoint_e01 i (h*g)
  rw [push_mul,matchFamily,align]

theorem setting_iff (j k : Settings) :
    (∃ g : GroupOfMotions, push g (settingFamily j)=settingFamily k) ↔ classLabel j=classLabel k := by
  cases j with
  | none =>
    cases k with
    | none => exact ⟨fun _=>rfl,fun _=>⟨1,push_one _⟩⟩
    | some k =>
      constructor
      · rintro ⟨g,h⟩
        exact False.elim (disjoint_e01 _ g (h.trans (E01.sample_equal k)))
      · intro impossible;cases impossible
  | some j =>
    cases k with
    | none =>
      constructor
      · rintro ⟨g,h⟩
        exact False.elim (disjoint_e01 _ g⁻¹ ((reverse_transport h).trans (E01.sample_equal j)))
      · intro impossible;cases impossible
    | some k => exact (E01.sample_ambient_iff j k).trans Option.some_inj.symm

def ambientSetoid : Setoid Settings where
  r j k := ∃ g : GroupOfMotions, push g (settingFamily j)=settingFamily k
  iseqv := ⟨fun _=>(setting_iff ..).mpr rfl,fun h=>(setting_iff ..).mpr ((setting_iff ..).mp h).symm,
    fun h k=>(setting_iff ..).mpr (((setting_iff ..).mp h).trans ((setting_iff ..).mp k))⟩

theorem thirty_five_realized_five_classes :
    (∀ k : Settings, ∃ (I : Type) (B : I → Set Triple),
        PhysicalTiling (length true) B ∧ settingFamily k=bodyFamily B) ∧
      Nat.card Settings=35 ∧ Nat.card (Quotient ambientSetoid)=5 := by
  refine ⟨?_,by simp [Settings,E01.Sample],?_⟩
  · intro k
    cases k with
    | none => exact ⟨_,cells,physical,rfl⟩
    | some j => exact ⟨_,_,E01.physical_tilings _,E01.sample_equal j⟩
  · let f : Quotient ambientSetoid → Option (Fin 4) := Quotient.lift classLabel (fun a b h=>(setting_iff a b).mp h)
    have inj : Function.Injective f := by
      intro a b
      induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
          exact fun eq=>Quotient.sound ((setting_iff a b).mpr eq)
    have surj : Function.Surjective f := by
      intro i
      cases i with
      | none => exact ⟨Quotient.mk _ none,rfl⟩
      | some k =>
        refine ⟨Quotient.mk _ (some (Sum.inl ((![0,2,7,10] : Fin 4→Fin 14) k))),?_⟩
        change some (Language.label ((![0,2,7,10] : Fin 4→Fin 14) k))=some k
        fin_cases k <;> decide +kernel
    exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).trans (by simp)

end
end SquareHex.MixedMoves.Marked.NativeWalls.E04
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.disjoint_any_reader
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.setting_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.thirty_five_realized_five_classes
