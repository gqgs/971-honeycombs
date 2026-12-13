import E04WordFourAmbient

namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
open Set Census Census.Projective Census.Geometry Canonical SquareHex.KleinNearest Template Internal
noncomputable section

theorem disjoint_previous (k : E04.Settings) (g : GroupOfMotions) : push g family≠E04.settingFamily k := by
  cases k with
  | none => exact disjoint_zero g
  | some j => exact fun h=>disjoint_e01 _ g (h.trans (E01.sample_equal j))

theorem disjoint_any_reader (R : E01.ReaderFamilies.Record) (g : GroupOfMotions) : push g family≠R.family := by
  intro eq
  obtain ⟨i,_,h,align⟩:=E01.every_reader_realized R
  apply disjoint_e01 i (h*g)
  rw [push_mul,eq,align]

/-- A concrete erased facet and its two distinct atoms occur in a recovered
native cell at a reachable lift of state 4. -/
theorem erased_facet_witness : ∃ x : A.Label, x.val.1=4 ∧
    groupedBody marks x=groupedBody marks (A.cross x 3) ∧ (recovered (groupedBody marks x)).Nontrivial := by
  obtain ⟨x,hx⟩:=reached A.rootLabel (route 4)
  have state : x.val.1=4 := hx.trans (route_ok 4)
  let y:=A.cross x 3
  have on : marks x.val.1=true := (congrFun literal_mask _).trans (state.symm ▸ (by decide +kernel : mask 4=true))
  have path : cluster marks x y := Relation.ReflTransGen.single ⟨3,rfl,Or.inr on⟩
  have sym : erasedSymmetric (V:=T) marks := literal_mask.symm ▸ symmetric
  have eq:=same_region packets sym path
  have bodyEq : groupedBody marks x=groupedBody marks y := (image_injective.mpr flat_inj) eq
  have diff : modeledBody x≠modeledBody y := by
    intro id
    have h := (bit_iff_common packets (fun _=>false) (fun _=>rfl) (AtomicPhysical.zero_supports packets) x).mpr
      (show commonBody (fun _=>false) x y from ⟨x,by rw [physical_atom packets,unmarked_model packets (fun _=>rfl)],
        by rw [physical_atom packets,unmarked_model packets (fun _=>rfl),id]⟩)
    contradiction
  refine ⟨x,state,bodyEq,?_⟩
  rw [(per_cell x).2]
  exact ⟨_,mem_image_of_mem _ (show cluster marks x x from .refl),_,mem_image_of_mem _ path,diff⟩

abbrev Settings := Option E04.Settings
def settingFamily : Settings → Set (Set Point)
  | none => family
  | some k => E04.settingFamily k
def classKey : Settings → Option (Quotient E04.ambientSetoid) := Option.map (Quotient.mk E04.ambientSetoid)

theorem setting_iff (j k : Settings) :
    (∃ g : GroupOfMotions,push g (settingFamily j)=settingFamily k) ↔ classKey j=classKey k := by
  cases j with
  | none =>
    cases k with
    | none => exact ⟨fun _=>rfl,fun _=>⟨1,push_one _⟩⟩
    | some k =>
      constructor
      · rintro ⟨g,h⟩;exact False.elim (disjoint_previous k g h)
      · intro h;cases h
  | some j =>
    cases k with
    | none =>
      constructor
      · rintro ⟨g,h⟩;apply False.elim;apply disjoint_previous j g⁻¹
        change push g⁻¹ (settingFamily none)=settingFamily (some j)
        rw [←h,←push_mul,inv_mul_cancel,push_one]
      · intro h;cases h
    | some k =>
      exact ⟨fun h=>congrArg some (Quotient.sound (s:=E04.ambientSetoid) h),
        fun h=>Quotient.exact (Option.some_injective _ h)⟩

def ambientSetoid : Setoid Settings where
  r j k := ∃ g : GroupOfMotions,push g (settingFamily j)=settingFamily k
  iseqv := ⟨fun _=>(setting_iff ..).mpr rfl,fun h=>(setting_iff ..).mpr ((setting_iff ..).mp h).symm,
    fun h k=>(setting_iff ..).mpr (((setting_iff ..).mp h).trans ((setting_iff ..).mp k))⟩

theorem thirty_six_realized_six_classes :
    (∀ k : Settings, ∃ (I : Type) (B : I → Set Triple),
      PhysicalTiling (length true) B ∧ settingFamily k=bodyFamily B) ∧
    Nat.card Settings=36 ∧ Nat.card (Quotient ambientSetoid)=6 := by
  have old:=E04.thirty_five_realized_five_classes
  refine ⟨?_,by simp [Settings,E04.Settings,E01.Sample],?_⟩
  · intro k;cases k with
    | none => exact ⟨_,cells,physical,rfl⟩
    | some j => exact old.1 j
  · let f : Quotient ambientSetoid → Option (Quotient E04.ambientSetoid) :=
      Quotient.lift classKey (fun a b h=>(setting_iff a b).mp h)
    have inj : Function.Injective f := by
      intro a b
      induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
          exact fun h=>Quotient.sound ((setting_iff a b).mpr h)
    have surj : Function.Surjective f := by
      intro i;cases i with
      | none => exact ⟨Quotient.mk _ none,rfl⟩
      | some i =>
        induction i using Quotient.inductionOn with | _ k =>
          exact ⟨Quotient.mk _ (some k),rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).trans (by simp [old.2.2])

end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.disjoint_any_reader
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.erased_facet_witness
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.setting_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.thirty_six_realized_six_classes
