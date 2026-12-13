import ConeEuler
import CyclicWedges
import PaletteGeometry

/-! Combinatorial and metric incidence suffice for the inventory of an
actual complete linear cone fan. Faces and rays are arbitrary finite types. -/
namespace FreeInventory
open Census.Geometry Variable Variable.Certified
noncomputable section
variable {F R E : Type*} [Fintype F] [Fintype R] [AddCommGroup E] [Module ℝ E]

def tileRow : Kind → Row
  | .tetra => ⟨3,0,0,0,0⟩
  | .truncatedTetra => ⟨0,2,1,0,0⟩
  | .truncatedOcta => ⟨0,0,0,2,1⟩

def kindCount (kind : F→Kind) (k : Kind) : Nat := ∑ f, if kind f=k then 1 else 0

private theorem by_kind (kind : F→Kind) (a : Kind→Nat) :
    (∑ f, a (kind f))=a .tetra*kindCount kind .tetra +
      a .truncatedTetra*kindCount kind .truncatedTetra + a .truncatedOcta*kindCount kind .truncatedOcta := by
  classical
  unfold kindCount
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  cases h : kind f <;> simp [h]

variable [DecidableEq R]

def rayCount (A : Cone.Fan F R E) (tag : F→Fin 3→Wedge) (v : R) (w : Wedge) : Nat :=
  ∑ f, ∑ i, if A.tip f i=v ∧ tag f i=w then 1 else 0

def rayRow (A : Cone.Fan F R E) (tag : F→Fin 3→Wedge) (v : R) : Row :=
  ⟨rayCount A tag v .t33,rayCount A tag v .u36,rayCount A tag v .u66,
    rayCount A tag v .v46,rayCount A tag v .v66⟩

theorem ray_entry (A : Cone.Fan F R E) (tag : F→Fin 3→Wedge) (v : R) (w : Wedge) :
    (rayRow A tag v).entry w=rayCount A tag v w := by cases w <;> rfl

/-- Wedge angles sum to one turn at each ray. Their counts are computed
from the actual face-ray incidence. No cyclic order or auxiliary face labels
are needed at this metric. -/
structure LinkData (A : Cone.Fan F R E) where
  kind : F→Kind
  tag : F→Fin 3→Wedge
  cellTags : ∀ f w, (∑ i, if tag f i=w then 1 else 0 : Nat) = (tileRow (kind f)).entry w
  turn : ∀ v, (rayRow A tag v).angle (1/9) = 2*Real.pi

namespace LinkData
variable {A : Cone.Fan F R E} (L : LinkData A)

private theorem balance (w : Wedge) :
    (∑ v, (rayRow A L.tag v).entry w) =
      (tileRow .tetra).entry w*kindCount L.kind .tetra +
      (tileRow .truncatedTetra).entry w*kindCount L.kind .truncatedTetra +
      (tileRow .truncatedOcta).entry w*kindCount L.kind .truncatedOcta := by
  classical
  calc
    _ = ∑ v, ∑ f, ∑ i, if A.tip f i=v ∧ L.tag f i=w then 1 else 0 := by
      simp_rw [ray_entry,rayCount]
    _ = ∑ f, ∑ v, ∑ i, if A.tip f i=v ∧ L.tag f i=w then 1 else 0 := Finset.sum_comm
    _ = ∑ f, ∑ i, ∑ v, if A.tip f i=v ∧ L.tag f i=w then 1 else 0 := by
      apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
    _ = ∑ f, (tileRow (L.kind f)).entry w := by
      apply Finset.sum_congr rfl
      intro f _
      rw [←L.cellTags]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : L.tag f i=w <;> simp [h]
    _ = _ := by_kind L.kind (fun k => (tileRow k).entry w)

private theorem three_relations (v : R) :
    let r := rayRow A L.tag v
    r.b=2*r.a ∧ r.d+2*r.e=2*r.a+2*r.c ∧ 6*r.a+2*r.c+r.d=8 := by
  have hit := fixed_row_turn _ (L.turn v)
  simp only [fixedFans,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with h|h|h|h|h <;> simp [h]

theorem inventory :
    kindCount L.kind .tetra=8 ∧ kindCount L.kind .truncatedTetra=24 ∧ kindCount L.kind .truncatedOcta=24 := by
  classical
  let r (v : R) := rayRow A L.tag v
  have eq₁ : (∑ v, (r v).b) = ∑ v, 2*(r v).a :=
    Finset.sum_congr rfl (fun v _ => (L.three_relations v).1)
  have eq₂ : (∑ v, ((r v).d+2*(r v).e)) = ∑ v, (2*(r v).a+2*(r v).c) :=
    Finset.sum_congr rfl (fun v _ => (L.three_relations v).2.1)
  have eq₃ : (∑ v, (6*(r v).a+2*(r v).c+(r v).d)) = ∑ _v : R, 8 :=
    Finset.sum_congr rfl (fun v _ => (L.three_relations v).2.2)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul] at eq₁ eq₂ eq₃
  have a := L.balance .t33
  have b := L.balance .u36
  have c := L.balance .u66
  have d := L.balance .v46
  have e := L.balance .v66
  simp [Row.entry,tileRow] at a b c d e
  dsimp [r] at eq₁ eq₂ eq₃
  have total := by_kind L.kind (fun _ => 1)
  simp at total
  have eu := A.euler
  omega

#print axioms inventory
end LinkData
end
end FreeInventory
