import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An elementary Euler count for a complete three-dimensional simplicial fan.
A generic direction and its negative each select one sector at each ray. In a
maximal cone their aggregate contribution is one, or three when one of the two
directions is in its interior. No integration or topological Euler formula. -/
namespace FreeInventory.Cone
open Finset
noncomputable section

variable {F R E : Type*} [ff : Fintype F] [rr : Fintype R] [AddCommGroup E] [Module ℝ E]

/-- Each maximal cone is specified by its three coefficient functionals. At
a ray in its boundary the common-face property identifies a generator of the
cone. Coordinates are normalized on the generator used by every cone. -/
structure Fan (F R E : Type*) [AddCommGroup E] [Module ℝ E] where
  tip : F → Fin 3 → R
  ray : R → E
  coeff : F → Fin 3 → (E →ₗ[ℝ] ℝ)
  delta : ∀ f i j, coeff f i (ray (tip f j)) = if i=j then 1 else 0
  cover : ∀ x, ∃ f, ∀ i, 0≤coeff f i x
  disjoint : ∀ x f g, (∀ i, 0<coeff f i x) → (∀ i, 0<coeff g i x) → f=g
  rayFace : ∀ r f, (∀ i, 0≤coeff f i (ray r)) → ∃ j, tip f j=r

private theorem perturb {I : Type*} [Fintype I] (a b : I→ℝ) :
    ∃ s>0, ∀ i, a i≠0 →
      a i+s*b i≠0 ∧ (0<a i+s*b i ↔ 0<a i) := by
  classical
  let total := ∑ i, |b i / a i|
  have htotal : 0≤total := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let s := 1/(1+total)
  have pos : 0<1+total := by linarith
  have sp : 0<s := one_div_pos.mpr pos
  refine ⟨s,sp,?_⟩
  intro i hi
  have single : |b i/a i|≤total := Finset.single_le_sum (fun j _ => abs_nonneg (b j/a j)) (Finset.mem_univ i)
  have less : s*|b i/a i|<1 := by
    change 1/(1+total)*_ < _
    rw [one_div_mul_eq_div,div_lt_one pos]; linarith
  have bound := mul_le_mul_of_nonneg_left (neg_abs_le (b i/a i)) sp.le
  have fact : 0<1+s*(b i/a i) := by nlinarith only [less,bound]
  have eq : a i+s*b i=a i*(1+s*(b i/a i)) := by field_simp [hi]
  rw [eq]
  exact ⟨mul_ne_zero hi fact.ne',mul_pos_iff_of_pos_right fact⟩

private theorem avoid_forms {I : Type*} [Fintype I] (L : I→(E→ₗ[ℝ]ℝ))
    (nz : ∀ i, ∃ y, L i y≠0) : ∃ q, ∀ i, L i q≠0 := by
  classical
  suffices h : ∀ s : Finset I, ∃ q, ∀ i∈s, L i q≠0 by simpa using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert j s hj ih =>
    obtain ⟨q,hq⟩ := ih
    by_cases ok : L j q≠0
    · exact ⟨q,by simpa only [Finset.forall_mem_insert] using And.intro ok hq⟩
    obtain ⟨y,hy⟩ := nz j
    obtain ⟨t,tp,keep⟩ := perturb (fun i => L i q) (fun i => L i y)
    refine ⟨q+t • y,?_⟩
    simp only [Finset.forall_mem_insert,map_add,map_smul,smul_eq_mul]
    exact ⟨by simpa [not_ne_iff.mp ok] using mul_ne_zero tp.ne' hy,fun i hi => (keep i (hq i hi)).1⟩

namespace Fan
variable (A : Fan F R E)
def Generic (q : E) := ∀ f i, A.coeff f i q ≠ 0
def Inside (q : E) (f : F) := ∀ i, 0 < A.coeff f i q
def Sector (q : E) (f : F) (i : Fin 3) := ∀ j, j≠i → 0 < A.coeff f j q

include ff in
theorem generic_exists : ∃ q, A.Generic q := by
  have nz (p : F×Fin 3) : ∃ y, A.coeff p.1 p.2 y≠0 := by
    exact ⟨A.ray (A.tip p.1 p.2),by rw [A.delta,if_pos rfl]; norm_num⟩
  obtain ⟨q,h⟩ := avoid_forms (fun p : F×Fin 3 => A.coeff p.1 p.2) nz
  exact ⟨q,fun f i => h (f,i)⟩

theorem generic_neg {q : E} (g : A.Generic q) : A.Generic (-q) := by
  intro f i; simpa only [map_neg,neg_ne_zero] using g f i

private theorem owner {q : E} (g : A.Generic q) : ∃! f, A.Inside q f := by
  obtain ⟨f,h⟩ := A.cover q
  have pos : A.Inside q f := fun i => lt_of_le_of_ne (h i) (Ne.symm (g f i))
  exact ⟨f,pos,fun x hx => A.disjoint q x f hx pos⟩

private theorem same_tip (f : F) : Function.Injective (A.tip f) := by
  intro i j eq
  by_contra h
  have := congrArg (fun r => A.coeff f i (A.ray r)) eq
  simpa [A.delta,h] using this

include ff in
theorem ray_owner {q : E} (g : A.Generic q) (r : R) :
    ∃! p : F×Fin 3, A.tip p.1 p.2=r ∧ A.Sector q p.1 p.2 := by
  let v := A.ray r
  obtain ⟨s,sp,keep⟩ := perturb (fun p : F×Fin 3 => A.coeff p.1 p.2 v)
    (fun p => A.coeff p.1 p.2 q)
  let z := v+s • q
  have eq (f i) : A.coeff f i z=A.coeff f i v+s*A.coeff f i q := by simp [z]
  have gen : A.Generic z := by
    intro f i
    rw [eq]
    by_cases h : A.coeff f i v=0
    · simpa [h] using mul_ne_zero sp.ne' (g f i)
    · exact (keep (f,i) h).1
  obtain ⟨f,inside,unique⟩ := A.owner gen
  have closure (i) : 0≤A.coeff f i v := by
    by_cases h : A.coeff f i v=0
    · exact h.ge
    · exact ((keep (f,i) h).2.mp (by rw [←eq]; exact inside i)).le
  obtain ⟨i,tip⟩ := A.rayFace r f closure
  have atTip (b : F) (j k : Fin 3) (hj : A.tip b j=r) :
      A.coeff b k v = if k=j then 1 else 0 := by
    change A.coeff b k (A.ray r)=_; rw [←hj,A.delta]
  have select (b : F) (j : Fin 3) (hj : A.tip b j=r) : A.Inside z b ↔ A.Sector q b j := by
    constructor
    · intro inz k hk
      have h := inz k
      rw [eq,atTip b j k hj,if_neg hk,zero_add] at h
      exact pos_of_mul_pos_right h sp.le
    · intro sector k
      rw [eq]
      by_cases h : k=j
      · have a : 0<A.coeff b k v := by rw [atTip b j k hj,if_pos h]; norm_num
        exact (keep (b,k) a.ne').2.mpr a
      · rw [atTip b j k hj,if_neg h,zero_add]
        exact mul_pos sp (sector k h)
  refine ⟨(f,i),⟨tip,(select f i tip).mp inside⟩,?_⟩
  rintro ⟨b,j⟩ ⟨t,sec⟩
  obtain rfl := unique _ ((select b j t).mpr sec)
  exact Prod.ext rfl (A.same_tip _ (t.trans tip.symm))

/- On the plane transverse to a ray, the closed sectors cover even on walls,
and two distinct strict sectors never overlap. -/
include ff in
theorem transverse_cover (r : R) (q : E) :
    ∃ f i, A.tip f i=r ∧ ∀ j, j≠i → 0≤A.coeff f j q := by
  let v := A.ray r
  obtain ⟨s,sp,keep⟩ := perturb (fun p : F×Fin 3 => A.coeff p.1 p.2 v)
    (fun p => A.coeff p.1 p.2 q)
  obtain ⟨f,has⟩ := A.cover (v+s • q)
  have h (j) : 0≤A.coeff f j v+s*A.coeff f j q := by simpa using has j
  have base (j) : 0≤A.coeff f j v := by
    by_cases z : A.coeff f j v=0
    · exact z.ge
    · exact ((keep (f,j) z).2.mp (lt_of_le_of_ne (h j) (Ne.symm (keep (f,j) z).1))).le
  obtain ⟨i,tip⟩ := A.rayFace r f base
  refine ⟨f,i,tip,?_⟩
  intro j ne
  have p := h j
  change 0≤A.coeff f j (A.ray r)+_ at p
  rw [←tip,A.delta,if_neg ne,zero_add] at p
  exact nonneg_of_mul_nonneg_right p sp

include ff in
theorem transverse_disjoint {f g : F} {i j : Fin 3} (tip : A.tip f i=A.tip g j)
    {q : E} (pf : A.Sector q f i) (pg : A.Sector q g j) : f=g ∧ i=j := by
  let r := A.tip f i
  let v := A.ray r
  obtain ⟨s,sp,keep⟩ := perturb (fun p : F×Fin 3 => A.coeff p.1 p.2 v)
    (fun p => A.coeff p.1 p.2 q)
  have inside (b : F) (k : Fin 3) (same : A.tip b k=r) (sec : A.Sector q b k) :
      A.Inside (v+s • q) b := by
    intro l
    have d : A.coeff b l v=if l=k then 1 else 0 := by
      change A.coeff b l (A.ray r)=_; rw [←same,A.delta]
    rw [map_add,map_smul,smul_eq_mul]
    by_cases eq : l=k
    · have positive : 0<A.coeff b l v := by rw [d,if_pos eq]; norm_num
      exact (keep (b,l) positive.ne').2.mpr positive
    · rw [d,if_neg eq,zero_add]; exact mul_pos sp (sec l eq)
  obtain rfl := A.disjoint _ f g (inside f i rfl pf) (inside g j tip.symm pg)
  exact ⟨rfl,A.same_tip f tip⟩

private theorem one_indicator {I : Type*} [Fintype I] (P : I→Prop) [DecidablePred P]
    (w : ∃! i, P i) : (∑ i, if P i then 1 else 0 : Nat) = 1 := by
  classical
  obtain ⟨i,hi,un⟩ := w
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ diff; exact if_neg (fun h => diff (un j h))
  · simp

private theorem count_sectors {I J : Type*} [Fintype I] [Fintype J] (dest : I→J)
    (P : I→Prop) [DecidablePred P] (w : ∀ j, ∃! i, dest i=j ∧ P i) :
    (∑ i, if P i then 1 else 0 : Nat)=Fintype.card J := by
  classical
  calc
    _ = ∑ i, ∑ j, if dest i=j ∧ P i then 1 else 0 := by
      apply Finset.sum_congr rfl; intro i _
      by_cases h : P i <;> simp [h]
    _ = ∑ j, ∑ i, if dest i=j ∧ P i then 1 else 0 := Finset.sum_comm
    _ = _ := by simp_rw [one_indicator _ (w _)]; simp

private def interest (b : Fin 3 → Bool) (i : Fin 3) : Bool :=
  (List.finRange 3).all (fun j => decide (j=i) || b j)
private def amount (b : Fin 3 → Bool) : Nat :=
  ∑ i, if interest b i then 1 else 0
private def filled (b : Fin 3 → Bool) : Nat :=
  if (List.finRange 3).all b then 1 else 0

private theorem local_identity (b : Fin 3→Bool) :
    amount b + amount (fun i => !(b i)) = 1+2*(filled b+filled (fun i => !(b i))) := by
  revert b; decide +kernel

private noncomputable def signs (q : E) (f : F) (i : Fin 3) : Bool :=
  decide (0<A.coeff f i q)

private theorem bit_sector (q : E) (f : F) (i : Fin 3) :
    interest (A.signs q f) i=true ↔ A.Sector q f i := by
  simp [interest,signs,Sector]
  constructor
  · intro h j ne; exact (h j).resolve_left ne
  · intro h j; by_cases eq : j=i; exact Or.inl eq; exact Or.inr (h j eq)

private theorem count_amount {q : E} (g : A.Generic q) :
    (∑ f, amount (A.signs q f))=Fintype.card R := by
  classical
  have h := count_sectors (fun p : F×Fin 3 => A.tip p.1 p.2)
    (fun p => interest (A.signs q p.1) p.2=true) (fun r => by
      simpa only [A.bit_sector] using A.ray_owner g r)
  rw [Fintype.sum_prod_type] at h
  exact h

private theorem count_filled {q : E} (g : A.Generic q) : (∑ f, filled (A.signs q f))=1 := by
  classical
  unfold filled
  apply one_indicator
  simpa [signs,Inside,List.all_eq_true] using A.owner g

include A in
theorem euler : 2*Fintype.card R = Fintype.card F+4 := by
  classical
  obtain ⟨q,g⟩ := A.generic_exists
  have gn := A.generic_neg g
  have flip (f : F) : (fun i => !(A.signs q f i)) = A.signs (-q) f := by
    funext i; by_cases h : 0<A.coeff f i q
    · simp [signs,h,not_lt.mpr h.le]
    · have hn := lt_of_le_of_ne (le_of_not_gt h) (g f i)
      simp [signs,h,hn]
  have eq (f : F) := local_identity (A.signs q f)
  simp only [flip] at eq
  have total : (∑ f : F, (amount (A.signs q f)+amount (A.signs (-q) f))) =
      ∑ f : F, (1+2*(filled (A.signs q f)+filled (A.signs (-q) f))) :=
    Finset.sum_congr rfl (fun f _ => eq f)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
    A.count_amount g,A.count_amount gn,A.count_filled g,A.count_filled gn] at total
  simp at total
  omega

#print axioms euler
#print axioms generic_exists
#print axioms ray_owner
end Fan
end
end FreeInventory.Cone
