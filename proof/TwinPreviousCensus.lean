import TwinJointLabels
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Joined
open Set _root_.Census _root_.Census.Geometry Canonical
open private aligned from FrontierComposedCensus
open private fullOf composeFull reverseFull from E08Row12Census
noncomputable section
variable {A : Type} {B : A→Set (Set Point)} {f : A→Census.Core}
private theorem anchor_exists (old : ∀ a,ProperMaps (Census.coreFamily (f a)) (B a)) (onto : Function.Surjective f)
    (j : Fin 9) : ∃ y : R12.Plus A,ProperMaps (Small.refBody (oldRef (oldIndex j))) (R12.bodies B y) ∧ R12.label f y=oldKey j := by
  have refOnto : Function.Surjective (@Small.ref A f) := by
    rintro (c|n)
    · obtain ⟨a,e⟩:=onto c;exact ⟨.inl a,congrArg Sum.inl e⟩
    · obtain ⟨a,e⟩:=(by decide +kernel : ∀ n : Fin 13,∃ a : Fin 19,Small.label a=n) n
      exact ⟨.inr a,congrArg Sum.inr e⟩
  obtain ⟨y,eq⟩:=refOnto (oldRef (oldIndex j))
  have key : oldNumber (Small.key f y)=oldIndex j := by
    change oldNumber (Small.refKey (Small.ref f y))=oldIndex j;rw [eq,ref_number]
  have p:=aligned old y
  rw [key] at p
  exact ⟨.inl (.inl y),p,congrArg (fun z=>Sum.inl (oldCode z)) key⟩
private theorem exclude {X : Set (Set Point)} (old : ∀ a,ProperMaps (Census.coreFamily (f a)) (B a))
    (small : ∀ {Y k} (d : LegacyView Y k),d.size<132 → ¬Census.FullMaps X Y)
    (r12 : ∀ j,¬Census.FullMaps X (R12.fam (R12.word j))) (y : R12.Plus A) : ¬Census.FullMaps X (R12.bodies B y) := by
  rcases y with (y|y)|j
  · intro h
    exact small (oldView _) (past_bound _) (composeFull h (fullOf (aligned old y).symm))
  · exact small (R12.priorView y) (by change 88<132;decide)
  · exact r12 j
private theorem apart (old : ∀ a,ProperMaps (Census.coreFamily (f a)) (B a)) (x : Settings) (hn : fresh (label x)=true)
    (y : R12.Plus A) : ¬Census.FullMaps (bodies x) (R12.bodies B y) := by
  rcases x with i|i
  · exact exclude old (M137.tooSmall i hn) (fun t=>M137.notRow12 i t hn) y
  · exact exclude old (M139.tooSmall i hn) (fun t=>M139.notRow12 i t hn) y
private theorem across (old : ∀ a,ProperMaps (Census.coreFamily (f a)) (B a)) (onto : Function.Surjective f)
    (x : Settings) (y : R12.Plus A) :
    (Census.FullMaps (bodies x) (R12.bodies B y) → convert (label x)=.inl (R12.label f y)) ∧
    (convert (label x)=.inl (R12.label f y) → ProperMaps (bodies x) (R12.bodies B y)) := by
  cases hn : fresh (label x) with
  | true =>
    simp only [convert,hn,if_true];exact ⟨fun h=>(apart old x hn y h).elim,fun h=>by cases h⟩
  | false =>
    let j:=sharedSlot (label x)
    have eq : shared j=label x:=fresh_false hn
    obtain ⟨a,anchor,key⟩:=anchor_exists old onto j
    have move : ProperMaps (bodies x) (R12.bodies B a) := (alignment x).symm.trans ((eq ▸ shared_old j).trans anchor)
    have prev:=R12.comparisons old a y
    simp only [convert,hn,Bool.false_eq_true,if_false,Sum.inl.injEq]
    exact ⟨fun h=>key.symm.trans (prev.1.mp (composeFull (fullOf move.symm) h)),
      fun e=>move.trans (prev.2.mpr (key.trans e))⟩
abbrev Population (A : Type) := R12.Plus A ⊕ Settings
def family (B : A→Set (Set Point)) : Population A→Set (Set Point) := Sum.elim (R12.bodies B) bodies
def number (f : A→Census.Core) : Population A→TotalCode := Sum.elim (Sum.inl ∘ R12.label f) (convert ∘ label)
theorem correspondence (old : ∀ a,ProperMaps (Census.coreFamily (f a)) (B a)) (onto : Function.Surjective f) (x y : Population A) :
    (Census.FullMaps (family B x) (family B y) ↔ number f x=number f y) ∧
    (ProperMaps (family B x) (family B y) ↔ number f x=number f y) := by
  have pair : (Census.FullMaps (family B x) (family B y) → number f x=number f y) ∧
      (number f x=number f y → ProperMaps (family B x) (family B y)) := by
    rcases x with x|x <;> rcases y with y|y
    · have p:=R12.comparisons old x y
      exact ⟨fun h=>congrArg Sum.inl (p.1.mp h),fun e=>p.2.mpr (Sum.inl.inj e)⟩
    · have p:=across old onto y x;exact ⟨fun h=>(p.1 (reverseFull h)).symm,fun e=>(p.2 e.symm).symm⟩
    · exact across old onto x y
    · have p:=congruent x y;exact ⟨fun h=>congrArg convert (p.1.mp h),fun e=>p.2.mpr (convert_inj e)⟩
  exact ⟨⟨pair.1,fun e=>fullOf (pair.2 e)⟩,⟨fun h=>pair.1 (fullOf h),pair.2⟩⟩
def allAmbient (B : A→Set (Set Point)) : Setoid (Population A) where
  r x y:=Census.FullMaps (family B x) (family B y)
  iseqv:=⟨fun _=>⟨1,push_one _⟩,reverseFull,composeFull⟩
def allProper (B : A→Set (Set Point)) : Setoid (Population A) where
  r x y:=ProperMaps (family B x) (family B y)
  iseqv:=⟨fun _=>ProperMaps.refl _,ProperMaps.symm,ProperMaps.trans⟩
private theorem total (old : ∀ a,ProperMaps (Census.coreFamily (f a)) (B a)) (onto : Function.Surjective f) :
    Nat.card (Quotient (allAmbient B))=971 ∧ Nat.card (Quotient (allProper B))=971 := by
  have sur : Function.Surjective (number f) := by
    rintro ((k|i)|j)
    · obtain ⟨x,e⟩:=union_onto onto k;exact ⟨.inl (.inl x),congrArg (fun z=>Sum.inl (Sum.inl z)) e⟩
    · exact ⟨.inl (.inr i.succ),rfl⟩
    · exact ⟨.inr (rep (unrank j)),(congrArg convert (label_rep _)).trans (inverse_fresh j)⟩
  have h : Nat.card (Quotient (Setoid.ker (number f)))=971 :=
    (Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ sur)).trans (by simp [TotalCode,PastCode,Frontier.Code])
  have a : allAmbient B=Setoid.ker (number f) := Setoid.ext fun x y=>(correspondence old onto x y).1
  have b : allProper B=Setoid.ker (number f) := Setoid.ext fun x y=>(correspondence old onto x y).2
  exact ⟨a ▸ h,b ▸ h⟩
theorem census_2237 : (∀ x,Small.Physical (family Census.coreFamily x)) ∧ Nat.card (Population Census.Core)=2237 ∧
    Nat.card (Quotient (allAmbient Census.coreFamily))=971 ∧ Nat.card (Quotient (allProper Census.coreFamily))=971 := by
  refine ⟨?_,?_,total (f:=id) (fun a=>ProperMaps.refl _) Function.surjective_id⟩
  · rintro (x|x)
    · exact R12.census_563.1 x
    · exact realized x
  · rw [Population,Nat.card_sum,R12.census_563.2.1,presentations]
theorem census_8209 : (∀ x,Small.Physical (family Batch.E15.physicalFamily x)) ∧ Nat.card (Population Batch.E15.Extended)=8209 ∧
    Nat.card (Quotient (allAmbient Batch.E15.physicalFamily))=971 ∧ Nat.card (Quotient (allProper Batch.E15.physicalFamily))=971 := by
  refine ⟨?_,?_,total Batch.E15.alignment (fun c=>⟨.inl (.inl c),rfl⟩)⟩
  · rintro (x|x)
    · exact R12.census_6535.1 x
    · exact realized x
  · rw [Population,Nat.card_sum,R12.census_6535.2.1,presentations]
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Joined
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Joined.correspondence
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Joined.census_2237
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Joined.census_8209
