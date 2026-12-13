import MixedVertexCompletions

/-! Doubling a rank-(2,3) ring constructs the entire edge residue for
all endpoint choices commuting with the two distant ranks. Archive menus
of partial endpoint maps can certify this commutation before any choices
are made. -/
namespace SquareHex.MixedMoves.EdgeCompletions
open Template VertexCompletions
noncomputable section
variable {S : Type*}

def doubled (V : Table S) : Table (S×Bool) where
  tag x := V.tag x.1
  next x r := if r=0 then (x.1,!x.2) else (V.next x.1 r,x.2)

def Distant (r : I4) := r≠0 ∧ r≠1
def Commutes (V : Table S) (z : S→S) := ∀ s r,Distant r → z (V.next s r)=V.next (z s) r

def descend {b : Bool} (V : Table S) (z : S→S) (inv : Function.Involutive z)
    (color : ∀ a,V.tag (z a)=V.tag a) (comm : Commutes V z) {s : S}
    (Q : Packet b (doubled V) (s,false) 1) : Packet b (withZero V z) s 1 := by
  let f : S×Bool→S := fun p=>if p.2 then z p.1 else p.1
  apply Q.map f
  · rintro ⟨a,c⟩; cases c <;> simp [f,doubled,withZero,color]
  · rintro ⟨a,c⟩ r ne
    by_cases ze : r=0
    · subst r; cases c <;> simp [f,doubled,withZero,inv a]
    · cases c <;> simp [f,doubled,withZero,ze,comm a r ⟨ze,ne⟩]

private theorem zero_tags : ∀ b e,(reads b e).rank=0 → (reads b e).src=(reads b e).dst := by decide

def packet {b : Bool} (V : Table S) (z : S→S) (ok : Valid b (withZero V z))
    (comm : Commutes V z) {s : S} (Q : Packet b (doubled V) (s,false) 1) :
    Packet b (withZero V z) s 1 := by
  have left s := ok s 0
  apply descend V z _ _ comm Q
  · intro a; simpa [withZero] using (left a).1
  · intro a
    have e := zero_tags _ _ (left a).2.2.1
    simpa [withZero] using ((left a).2.2.2.1.symm.trans (e.symm.trans (left a).2.1))

def partialCommutes (V : Table S) (p : S→Option S) :=
  ∀ s r,Distant r → p (V.next s r)=(p s).map (fun a=>V.next a r)

def select (choices : List (S→Option S)) (s : S) : S :=
  match choices with
  | [] => s
  | f::tail => (f s).getD (select tail s)

theorem menu_commutes (V : Table S) (choices : List (S→Option S))
    (good : ∀ f∈choices,partialCommutes V f) : Commutes V (select choices) := by
  induction choices with
  | nil => exact fun _ _ _=>rfl
  | cons f tail ih =>
    intro s r dr
    have next := good f (by simp) s r dr
    have prior := ih (fun a h=>good a (List.mem_cons_of_mem _ h)) s r dr
    cases e : f s <;> simp [select,next,e,prior]

def partialColor (V : Table S) (p : S→Option S) := ∀ s t,p s=some t → V.tag t=V.tag s

theorem select_color (V : Table S) (choices : List (S→Option S))
    (good : ∀ f∈choices,partialColor V f) (s : S) : V.tag (select choices s)=V.tag s := by
  induction choices with
  | nil => rfl
  | cons f tail ih =>
    cases eq : f s with
    | none => simpa [select,eq] using ih (fun a h=>good a (List.mem_cons_of_mem _ h))
    | some a => simpa [select,eq] using good f (by simp) s a eq

/-- Arbitrary option lists are allowed. Reciprocal pairs are kept, and
unmatched proposals are fixed. On actual involutions this is the identity
operation on the proposed map. -/
def reciprocal [DecidableEq S] (z : S→S) (s : S) := if z (z s)=s then z s else s

theorem mutual_involution [DecidableEq S] (z : S→S) : Function.Involutive (reciprocal z) := by
  intro a
  by_cases good : z (z a)=a
  · simp [reciprocal,good]
  · simp [reciprocal,good]

theorem mutual_agrees [DecidableEq S] {z : S→S} (good : Function.Involutive z) : reciprocal z=z := by
  funext a; simp [reciprocal,good a]

theorem mutual_commutes [DecidableEq S] (V : Table S) (z : S→S) (comm : Commutes V z)
    (inj : ∀ r,Distant r → Function.Injective (fun a=>V.next a r)) : Commutes V (reciprocal z) := by
  intro a r dr
  simp only [reciprocal,comm a r dr,comm (z a) r dr,(inj r dr).eq_iff]
  split <;> rfl

theorem mutual_color [DecidableEq S] (V : Table S) (z : S→S) (color : ∀ a,V.tag (z a)=V.tag a)
    (a : S) : V.tag (reciprocal z a)=V.tag a := by unfold reciprocal; split <;> simp [color]

theorem valid_completion {b : Bool} (V : Table S) (base : Valid b V) (fixed : ∀ a,V.next a 0=a)
    (z : S→S) (inv : Function.Involutive z) (color : ∀ a,V.tag (z a)=V.tag a) :
    Valid b (withZero V z) := by
  intro a r
  by_cases eq : r=0
  · subst r
    have h := base a 0
    simp only [code,fixed] at h
    simp only [withZero,if_pos,code,color,inv a]
    exact ⟨True.intro,h.2⟩
  · simpa [withZero,code,eq] using base a r

theorem menu_charts [DecidableEq S] {b : Bool} (V : Table S) (base : Valid b V) (fixed : ∀ a,V.next a 0=a)
    (menu : List (S→Option S)) (colors : ∀ p∈menu,partialColor V p)
    (comm : ∀ p∈menu,partialCommutes V p) (corners : ∀ s,Nonempty (Packet b (doubled V) (s,false) 1)) :
    let z := reciprocal (select menu)
    Valid b (withZero V z) ∧ ∀ s,Nonempty (Packet b (withZero V z) s 1) := by
  let z := reciprocal (select menu)
  have inv := mutual_involution (select menu)
  have col := mutual_color V _ (select_color V _ colors)
  have inj (r) (_ : Distant r) : Function.Injective (fun a=>V.next a r) :=
    (show Function.Involutive (fun a=>V.next a r) from fun a=>(base a r).1).injective
  have cc := mutual_commutes V _ (menu_commutes V _ comm) inj
  exact ⟨valid_completion V base fixed z inv col,fun s=>(corners s).map (descend V z inv col cc)⟩

def lookupEdge [DecidableEq S] : List (S×S)→S→Option S
  | [],_=>none
  | a::rest,s=>if s=a.1 then some a.2 else lookupEdge rest s

private theorem recorded [DecidableEq S] {ps : List (S×S)} {s t : S} (h : lookupEdge ps s=some t) :
    (s,t)∈ps := by
  induction ps with
  | nil => cases h
  | cons a rest ih =>
    by_cases eq : s=a.1
    · have target : a.2=t := Option.some.inj (by simpa [lookupEdge,eq] using h)
      exact List.mem_cons.mpr (Or.inl (Prod.ext eq target.symm))
    · exact List.mem_cons_of_mem _ (ih (by simpa [lookupEdge,eq] using h))

def checksOption [DecidableEq S] (V : Table S) (ps : List (S×S)) :=
  ∀ a∈ps,V.tag a.2=V.tag a.1 ∧ ∀ r,Distant r →
    lookupEdge ps (V.next a.1 r)=some (V.next a.2 r)

/-- The evaluator iterates over the listed pairs only. This avoids a decision
procedure that enumerates the Cartesian square of the quotient state type. -/
def optionCheck [DecidableEq S] (V : Table S) (ps : List (S×S)) : Bool :=
  ps.all (fun a=>decide (V.tag a.2=V.tag a.1) &&
    decide (lookupEdge ps (V.next a.1 2)=some (V.next a.2 2)) &&
    decide (lookupEdge ps (V.next a.1 3)=some (V.next a.2 3)))

theorem ofOptionCheck [DecidableEq S] {V : Table S} {ps : List (S×S)}
    (h : optionCheck V ps=true) : checksOption V ps := by
  intro a ha
  have yes := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
  refine ⟨yes.1.1,?_⟩
  intro r dr
  fin_cases r
  · exact False.elim (dr.1 rfl)
  · exact False.elim (dr.2 rfl)
  · exact yes.1.2
  · exact yes.2

theorem option_laws [DecidableEq S] {b : Bool} (V : Table S) (ok : Valid b V)
    (ps : List (S×S)) (test : checksOption V ps) :
    partialColor V (lookupEdge ps) ∧ partialCommutes V (lookupEdge ps) := by
  refine ⟨fun s t eq=>(test (s,t) (recorded eq)).1,?_⟩
  intro s r dr
  cases e : lookupEdge ps s with
  | some t => exact (test (s,t) (recorded e)).2 r dr
  | none =>
    cases f : lookupEdge ps (V.next s r) with
    | none => rfl
    | some t =>
      have bad := (test (V.next s r,t) (recorded f)).2 r dr
      rw [(ok s r).1,e] at bad
      cases bad

end
end SquareHex.MixedMoves.EdgeCompletions
#print axioms SquareHex.MixedMoves.EdgeCompletions.packet
#print axioms SquareHex.MixedMoves.EdgeCompletions.menu_commutes
#print axioms SquareHex.MixedMoves.EdgeCompletions.mutual_agrees
#print axioms SquareHex.MixedMoves.EdgeCompletions.menu_charts
