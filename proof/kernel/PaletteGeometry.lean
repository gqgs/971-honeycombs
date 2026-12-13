import Geometry
import InventoryAngles
import Mathlib.SetTheory.Cardinal.Finite

/-! The fixed Klein models and geometric predicates come unchanged from v1.0.1.
Only the incidence field is removed. The local area identity is a separate,
explicit obligation on these actual families. -/
namespace FreeInventory
open Census.Geometry
noncomputable section

structure Palette (X : Family) : Prop where
  models : ∀ c ∈ X, ∃ k g, modelCopy c k g
  covers : ∀ x : Point, ∃ c ∈ X, x ∈ c
  faceToFace : ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
    a ∩ b = ∅ ∨ (face a (a ∩ b) ∧ face b (a ∩ b))
  locallyFinite : ∀ R : ℝ, {c | c ∈ X ∧ ∃ x ∈ c, coshSq origin x ≤ R}.Finite

def TransitiveSites (X : Family) : Prop :=
  ∀ x, site X x → ∀ y, site X y → ∃ g : Motion, maps g X X ∧ g.toEquiv x = y

def corners (X : Family) (x : Point) (k : Kind) : Set Cell := {c | c∈X ∧ corner k c x}

theorem corners_finite (X : Family) (h : Palette X) (x : Point) (k : Kind) :
    (corners X x k).Finite := by
  apply (h.locallyFinite (coshSq origin x)).subset
  rintro c ⟨hc,g,cg,y,hy,rfl⟩
  refine ⟨hc, g.toEquiv y, ?_, le_rfl⟩
  rw [cg]
  exact ⟨y, fun _ _ hall => hall y hy, rfl⟩

def count (X : Family) (x : Point) (k : Kind) := Nat.card (corners X x k)

def AreaBudget (X : Family) (x : Point) : Prop :=
  count X x .tetra * cornerArea 8 8 8 +
  count X x .truncatedTetra * cornerArea 6 6 8 +
  count X x .truncatedOcta * cornerArea 6 6 7 = 4*Real.pi

theorem incidence_of_area (X : Family) (h : Palette X) (x : Point)
    (area : AreaBudget X x) (k : Kind) :
    Nonempty ({c : Cell // c ∈ X ∧ corner k c x} ≃ Fin (inventory k)) := by
  letI : Fintype (corners X x k) := (corners_finite X h x k).fintype
  obtain ⟨ht,hu,hv⟩ := inventory_of_area _ _ _ area
  have hc : count X x k = inventory k := by cases k <;> assumption
  change Nonempty (corners X x k ≃ Fin (inventory k))
  exact ⟨Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hc)⟩

def LocalAreaLaw : Prop := ∀ X, Palette X → ∀ x, site X x → AreaBudget X x

theorem eligible_iff (law : LocalAreaLaw) (X : Family) :
    Eligible X ↔ Palette X ∧ TransitiveSites X := by
  constructor
  · intro h
    exact ⟨⟨h.models,h.covers,h.faceToFace,h.locallyFinite⟩,h.vertexTransitive⟩
  · rintro ⟨h,t⟩
    exact ⟨h.models,h.covers,h.faceToFace,h.locallyFinite,
      fun x hx => incidence_of_area X h x (law X h x hx),t⟩

abbrev PaletteTiling := {X : Family // Palette X ∧ TransitiveSites X}

def full : Setoid PaletteTiling where
  r X Y := ∃ g, maps g X.val Y.val
  iseqv := ⟨fun X => ⟨Motion.id,maps_id X.val⟩,
    fun ⟨g,h⟩ => ⟨g.inv,maps_inv h⟩,
    fun ⟨g,a⟩ ⟨h,b⟩ => ⟨g.then h,maps_then a b⟩⟩

def proper : Setoid PaletteTiling where
  r X Y := ∃ g, maps g X.val Y.val ∧ preservesOrientation g
  iseqv := by
    constructor
    · intro X; exact ⟨Motion.id,maps_id _,fun _ _ _ _ => Iff.rfl⟩
    · rintro X Y ⟨g,h,s⟩
      refine ⟨g.inv,maps_inv h,?_⟩
      intro a b c d
      simpa [Motion.inv] using (s (g.toEquiv.symm a) (g.toEquiv.symm b)
        (g.toEquiv.symm c) (g.toEquiv.symm d)).symm
    · rintro X Y Z ⟨g,h,s⟩ ⟨g',h',s'⟩
      exact ⟨g.then g',maps_then h h',fun a b c d => (s a b c d).trans (s' _ _ _ _)⟩

private def sameFamilies (law : LocalAreaLaw) : PaletteTiling ≃ Tiling :=
  ⟨fun X => ⟨X.val,(eligible_iff law _).mpr X.property⟩,
   fun X => ⟨X.val,(eligible_iff law _).mp X.property⟩, fun _ => rfl, fun _ => rfl⟩

private def quotientEquiv {A B : Type*} (s : Setoid A) (t : Setoid B)
    (e : A ≃ B) (h : ∀ a b, s.r a b ↔ t.r (e a) (e b)) : Quotient s ≃ Quotient t where
  toFun := Quotient.map e fun {a b} hab => (h a b).mp hab
  invFun := Quotient.map e.symm fun {a b} hab => (h _ _).mpr (by simpa using hab)
  left_inv := by intro q; induction q using Quotient.inductionOn with | _ a => exact congrArg (Quotient.mk s) (e.symm_apply_apply a)
  right_inv := by intro q; induction q using Quotient.inductionOn with | _ b => exact congrArg (Quotient.mk t) (e.apply_symm_apply b)

theorem classes_of_area_law (law : LocalAreaLaw) :
    Nonempty (Quotient full ≃ Quotient ambient) ∧ Nonempty (Quotient proper ≃ Quotient oriented) :=
  ⟨⟨quotientEquiv _ _ (sameFamilies law) (fun _ _ => Iff.rfl)⟩,
   ⟨quotientEquiv _ _ (sameFamilies law) (fun _ _ => Iff.rfl)⟩⟩

#print axioms corners_finite
#print axioms incidence_of_area
#print axioms classes_of_area_law
end
end FreeInventory
