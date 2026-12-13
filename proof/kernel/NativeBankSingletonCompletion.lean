import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
namespace SquareHex.NativeBank
variable {A J : Type*} [DecidableEq A] [Fintype J]
/-- Each left piece is the zero-mark singleton of its atom. Right pieces have given supports. -/
def contains (support : J → A → Bool) : A ⊕ J → A → Bool
  | .inl b,a => decide (b=a)
  | .inr j,a => support j a
abbrev Good (support : J → A → Bool) (P : A ⊕ J → Bool) :=
  ∀ a : A, ∃! p : A ⊕ J, P p=true ∧ contains support p a=true
def positive (P : A ⊕ J → Bool) (j : J) := P (.inr j)
def expand (support : J → A → Bool) (q : J → Bool) : A ⊕ J → Bool
  | .inr j => q j
  | .inl a => decide (∀ j : J,q j=true → support j a=false)
def Compatible (support : J → A → Bool) (q : J → Bool) :=
  ∀ a j k, q j=true → q k=true → support j a=true → support k a=true → j=k
theorem forced {support : J → A → Bool} {P : A ⊕ J → Bool} (h : Good support P) : expand support (positive P)=P := by
  funext p
  rcases p with a|j
  · obtain ⟨x,hx,huni⟩ := h a
    cases atZero : P (.inl a) with
    | false =>
      cases x with
      | inl b =>
        have e : b=a := of_decide_eq_true hx.2
        subst b
        exact False.elim (by simp [atZero] at hx)
      | inr k =>
        have no : ¬ (∀ j : J,positive P j=true → support j a=false) :=
          fun f=>Bool.noConfusion (hx.2.symm.trans (f k hx.1))
        simpa [expand] using (decide_eq_false no)
    | true =>
      have fixed := huni (.inl a) ⟨atZero,by simp [contains]⟩
      have yes : ∀ j : J,positive P j=true → support j a=false := by
        intro j hp
        cases e : support j a with
        | false => rfl
        | true => exact False.elim (Sum.noConfusion ((huni (.inr j) ⟨hp,e⟩).trans fixed.symm))
      simpa [expand] using (decide_eq_true yes)
  · rfl

omit [Fintype J] in
theorem disjoint_of_cover {support : J → A → Bool} {P : A ⊕ J → Bool} (h : Good support P) :
    Compatible support (positive P) := by
  intro a j k hj hk sj sk
  obtain ⟨x,_,unique⟩:=h a
  exact Sum.inr.inj ((unique (.inr j) ⟨hj,sj⟩).trans (unique (.inr k) ⟨hk,sk⟩).symm)

theorem cover_of_disjoint {support : J → A → Bool} {q : J → Bool} (h : Compatible support q) :
    Good support (expand support q) := by
  intro a
  by_cases hit : ∃ k,q k=true ∧ support k a=true
  · obtain ⟨k,hk,sk⟩:=hit
    refine ⟨.inr k,⟨hk,sk⟩,?_⟩
    rintro (b|j) ⟨hp,hb⟩
    · have e : b=a:=of_decide_eq_true hb
      subst b
      have free : ∀ j : J,q j=true → support j a=false := of_decide_eq_true hp
      exact False.elim (Bool.noConfusion (sk.symm.trans (free k hk)))
    · exact congrArg Sum.inr (h a j k hp hk hb sk)
  · have free : ∀ j : J,q j=true → support j a=false := by
      intro j hj
      cases e : support j a with
      | false => rfl
      | true => exact False.elim (hit ⟨j,hj,e⟩)
    refine ⟨.inl a,⟨decide_eq_true free,by simp [contains]⟩,?_⟩
    rintro (b|j) ⟨hp,hb⟩
    · exact congrArg Sum.inl (of_decide_eq_true hb)
    · exact False.elim (hit ⟨j,hp,hb⟩)

/-- A disjoint selection of positive pieces has a unique completion by zero singletons. -/
def coverEquiv (support : J → A → Bool) :
    {P : A ⊕ J → Bool // Good support P} ≃ {q : J → Bool // Compatible support q} where
  toFun P:=⟨positive P.val,disjoint_of_cover P.property⟩
  invFun q:=⟨expand support q.val,cover_of_disjoint q.property⟩
  left_inv P:=Subtype.ext (forced P.property)
  right_inv _:=rfl
end SquareHex.NativeBank
#print axioms SquareHex.NativeBank.forced
#print axioms SquareHex.NativeBank.cover_of_disjoint
#print axioms SquareHex.NativeBank.coverEquiv
