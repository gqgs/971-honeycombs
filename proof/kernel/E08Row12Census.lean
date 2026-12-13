import E08AllDifferences
import E08ZeroReading
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal SquareHex.KleinNearest
open private aligned from FrontierComposedCensus
noncomputable section
private theorem fullOf {X Y} (h : ProperMaps X Y) : Census.FullMaps X Y := by obtain ⟨g,e,_⟩:=h;exact ⟨g,e⟩
private theorem composeFull {X Y Z} (a : Census.FullMaps X Y) (b : Census.FullMaps Y Z) : Census.FullMaps X Z := by
  obtain ⟨f,rfl⟩:=a;obtain ⟨g,rfl⟩:=b;exact ⟨g*f,push_mul ..⟩
private theorem reverseFull {X Y} (a : Census.FullMaps X Y) : Census.FullMaps Y X := by
  obtain ⟨g,rfl⟩:=a;exact ⟨g⁻¹,by rw [←push_mul,inv_mul_cancel,push_one]⟩
def anchor : Frontier.Settings := ⟨0,(0:Fin 1)⟩
theorem anchor_key : absKey anchor=0 := rfl
theorem align_zero : ProperMaps (physicalFamily anchor) (fam (word 0)) :=
  no_split anchor _ ((legacy_comparison anchor zeroView).mpr anchor_key)
def priorView (x : Frontier.Settings) : LegacyView (physicalFamily x) (absKey x) where
  size := 88
  root := 0
  T := Frontier.archived x.1
  mark := Frontier.literalMask x.1 (address x).2
  ok := Frontier.valid x.1
  packet := MixedBatch73M0S07.packets x.1
  symmetric := (all_realized x).sym
  walls := (all_realized x).walls
  recover := (all_realized x).intrinsic
  physicalEq := rfl
  connected := (coded x.1).connected
  decoder := (coded x.1).decoder x.2
variable {A : Type} {B : A→Set (Set Point)} {f : A→Census.Core}
theorem disjoint (old : ∀ a,ProperMaps (Census.coreFamily (f a)) (B a)) (i : Fin 11) (y : UnionSettings A) :
    ¬Census.FullMaps (fam (word i.succ)) (unionFamily B y) := by
  intro h
  rcases y with y|y
  · have link:=aligned old y
    exact (differences i).excludes (oldView _) (composeFull h (fullOf link.symm))
  · exact (differences i).excludes (priorView y) h
abbrev Plus (A : Type) := UnionSettings A ⊕ Fin 12
abbrev Reduced (A : Type) := UnionSettings A ⊕ Fin 11
def bodies (B : A→Set (Set Point)) : Plus A→Set (Set Point) := Sum.elim (unionFamily B) (fun i=>fam (word i))
def reducedBodies (B : A→Set (Set Point)) : Reduced A→Set (Set Point) := Sum.elim (unionFamily B) (fun i=>fam (word i.succ))
def project : Plus A→Reduced A := Sum.elim Sum.inl (Fin.cases (.inl (.inr anchor)) Sum.inr)
def label (f : A→Census.Core) : Plus A→(Code⊕Fin 11) := Sum.map (unionKey f) id ∘ project
theorem align (x : Plus A) : ProperMaps (reducedBodies B (project x)) (bodies B x) := by
  rcases x with x|i
  · exact ProperMaps.refl _
  · refine Fin.cases align_zero (fun _=>ProperMaps.refl _) i
private theorem reduced (old : ∀ a,ProperMaps (Census.coreFamily (f a)) (B a)) (x y : Reduced A) :
    (Census.FullMaps (reducedBodies B x) (reducedBodies B y) → Sum.map (unionKey f) id x=Sum.map (unionKey f) id y) ∧
    (Sum.map (unionKey f) id x=Sum.map (unionKey f) id y → ProperMaps (reducedBodies B x) (reducedBodies B y)) := by
  rcases x with x|i <;> rcases y with y|j
  · exact ⟨fun h=>congrArg Sum.inl ((union_full old x y).mp h),fun e=>(union_proper old x y).mpr (Sum.inl.inj e)⟩
  · exact ⟨fun h=>(disjoint old j x (reverseFull h)).elim,fun e=>by cases e⟩
  · exact ⟨fun h=>(disjoint old i y h).elim,fun e=>by cases e⟩
  · constructor
    · intro h;by_cases e : i=j
      · exact congrArg Sum.inr e
      · exact ((differences i).apart (fun z=>e (Fin.succ_injective _ z).symm) h).elim
    · intro e;have eq : i=j:=Sum.inr.inj e;subst j;exact ProperMaps.refl _
theorem comparisons (old : ∀ a,ProperMaps (Census.coreFamily (f a)) (B a)) (x y : Plus A) :
    (Census.FullMaps (bodies B x) (bodies B y) ↔ label f x=label f y) ∧
    (ProperMaps (bodies B x) (bodies B y) ↔ label f x=label f y) := by
  have a:=align (B:=B) x;have b:=align (B:=B) y;have mid:=reduced old (project x) (project y)
  have forward : Census.FullMaps (bodies B x) (bodies B y) → label f x=label f y :=
    fun h=>mid.1 (composeFull (fullOf a) (composeFull h (fullOf b.symm)))
  have back : label f x=label f y → ProperMaps (bodies B x) (bodies B y) := fun h=>a.symm.trans ((mid.2 h).trans b)
  exact ⟨⟨forward,fun e=>fullOf (back e)⟩,⟨fun h=>forward (fullOf h),back⟩⟩
theorem row_iff (i j : Fin 12) :
    (Census.FullMaps (fam (word i)) (fam (word j)) ↔ i=j) ∧ (ProperMaps (fam (word i)) (fam (word j)) ↔ i=j) := by
  have c:=comparisons (f:=id) (fun a=>ProperMaps.refl (Census.coreFamily a)) (.inr i) (.inr j)
  have e : label (id : Census.Core→Census.Core) (.inr i)=label id (.inr j) ↔ i=j := by
    refine ⟨?_,fun h=>congrArg (fun t=>label (id : Census.Core→Census.Core) (.inr t)) h⟩
    exact (by decide +kernel : ∀ a b : Fin 12,label (id : Census.Core→Census.Core) (.inr a)=label id (.inr b) → a=b) i j
  exact ⟨c.1.trans e,c.2.trans e⟩
def ambient (B : A→Set (Set Point)) : Setoid (Plus A) where
  r x y:=Census.FullMaps (bodies B x) (bodies B y)
  iseqv:=⟨fun _=>⟨1,push_one _⟩,reverseFull,composeFull⟩
def proper (B : A→Set (Set Point)) : Setoid (Plus A) where
  r x y:=ProperMaps (bodies B x) (bodies B y)
  iseqv:=⟨fun _=>ProperMaps.refl _,ProperMaps.symm,ProperMaps.trans⟩
private theorem total (old : ∀ a,ProperMaps (Census.coreFamily (f a)) (B a)) (onto : Function.Surjective f) :
    Nat.card (Quotient (ambient B))=143 ∧ Nat.card (Quotient (proper B))=143 := by
  have sur : Function.Surjective (label f) := by
    rintro (k|i)
    · obtain ⟨x,eq⟩:=union_onto onto k;exact ⟨.inl x,congrArg Sum.inl eq⟩
    · exact ⟨.inr i.succ,rfl⟩
  have c : Nat.card (Quotient (Setoid.ker (label f)))=143 :=
    (Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ sur)).trans (by simp)
  have a : ambient B=Setoid.ker (label f) := Setoid.ext fun x y=>(comparisons old x y).1
  have b : proper B=Setoid.ker (label f) := Setoid.ext fun x y=>(comparisons old x y).2
  exact ⟨a ▸ c,b ▸ c⟩
theorem census_563 : (∀ x,Small.Physical (bodies Census.coreFamily x)) ∧ Nat.card (Plus Census.Core)=563 ∧
    Nat.card (Quotient (ambient Census.coreFamily))=143 ∧ Nat.card (Quotient (proper Census.coreFamily))=143 := by
  refine ⟨?_,?_,total (f:=id) (fun i=>ProperMaps.refl (Census.coreFamily i)) Function.surjective_id⟩
  · rintro (x|i)
    · exact census_551.1 x
    · exact physical i
  · rw [Plus,Nat.card_sum,census_551.2.1];simp
theorem census_6535 : (∀ x,Small.Physical (bodies Batch.E15.physicalFamily x)) ∧ Nat.card (Plus Batch.E15.Extended)=6535 ∧
    Nat.card (Quotient (ambient Batch.E15.physicalFamily))=143 ∧ Nat.card (Quotient (proper Batch.E15.physicalFamily))=143 := by
  refine ⟨?_,?_,total Batch.E15.alignment (fun c=>⟨.inl (.inl c),rfl⟩)⟩
  · rintro (x|i)
    · exact census_6523.1 x
    · exact physical i
  · rw [Plus,Nat.card_sum,census_6523.2.1];simp
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.align_zero
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.disjoint
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.comparisons
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.row_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.census_563
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.census_6535
