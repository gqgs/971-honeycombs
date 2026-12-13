import SmallNineteen
import SmallActualMirrors
import NativeE15Census
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set _root_.Census _root_.Census.Geometry Canonical Internal SquareHex.KleinNearest
noncomputable section
abbrev Key := Census.Key ⊕ Fin 13
abbrev Reference := Census.Core ⊕ Fin 13
def refBody : Reference→Set (Set Point) := Sum.elim Census.coreFamily (fun i=>(rep i).family)
def refKey : Reference→Key := Sum.map Census.coreKey id

private theorem forget {X Y} (h : ProperMaps X Y) : Census.FullMaps X Y := by obtain ⟨g,eq,_⟩:=h;exact ⟨g,eq⟩
private theorem chain {X Y Z} (a : Census.FullMaps X Y) (b : Census.FullMaps Y Z) : Census.FullMaps X Z := by
  obtain ⟨f,rfl⟩:=a;obtain ⟨g,rfl⟩:=b;exact ⟨g*f,push_mul ..⟩
private theorem reverse {X Y} (h : Census.FullMaps X Y) : Census.FullMaps Y X := by
  obtain ⟨f,rfl⟩:=h;exact ⟨f⁻¹,by rw [←push_mul,inv_mul_cancel,push_one]⟩

theorem ref_full {x y : Reference} (h : Census.FullMaps (refBody x) (refBody y)) : refKey x=refKey y := by
  cases x with
  | inl x =>
    cases y with
    | inl y=>exact congrArg Sum.inl ((Census.core_iff x y).mp h)
    | inr y=>exact ((outside y x) (reverse h)).elim
  | inr x =>
    cases y with
    | inl y=>exact ((outside x y) h).elim
    | inr y=>exact congrArg Sum.inr (by by_contra ne;exact apart x y ne h : x=y)
theorem ref_proper {x y : Reference} (h : refKey x=refKey y) : ProperMaps (refBody x) (refBody y) := by
  cases x with
  | inl x =>
    cases y with
    | inl y=>exact proper_of_fix (Census.core_fixed x) ((Census.core_iff x y).mpr (Sum.inl.inj h))
    | inr y=>cases h
  | inr x =>
    cases y with
    | inl y=>cases h
    | inr y=>have eq : x=y:=Sum.inr.inj h;subst y;exact ProperMaps.refl _

def body {A : Type} (B : A→Set (Set Point)) : A⊕Fin 19→Set (Set Point) := Sum.elim B (fun i=>(entry19 i).family)
def ref {A : Type} (f : A→Census.Core) : A⊕Fin 19→Reference := Sum.map f label
def key {A : Type} (f : A→Census.Core) (x : A⊕Fin 19) : Key := refKey (ref f x)
def ambient {A : Type} (B : A→Set (Set Point)) : Setoid (A⊕Fin 19) where
  r x y := Census.FullMaps (body B x) (body B y)
  iseqv := ⟨fun _=>⟨1,push_one _⟩,reverse,chain⟩
def proper {A : Type} (B : A→Set (Set Point)) : Setoid (A⊕Fin 19) where
  r x y := ProperMaps (body B x) (body B y)
  iseqv := ⟨fun _=>ProperMaps.refl _,ProperMaps.symm,ProperMaps.trans⟩

private theorem alignment {A : Type} {B : A→Set (Set Point)} {f : A→Census.Core}
    (old : ∀ i,ProperMaps (Census.coreFamily (f i)) (B i)) (x : A⊕Fin 19) :
    ProperMaps (refBody (ref f x)) (body B x) := by
  cases x with
  | inl i=>exact old i
  | inr i=>exact (align i).symm

theorem compare {A : Type} {B : A→Set (Set Point)} {f : A→Census.Core}
    (old : ∀ i,ProperMaps (Census.coreFamily (f i)) (B i)) (x y : A⊕Fin 19) :
    (Census.FullMaps (body B x) (body B y) ↔ key f x=key f y) ∧
    (ProperMaps (body B x) (body B y) ↔ key f x=key f y) := by
  have a:=alignment old x;have b:=alignment old y
  have nec : Census.FullMaps (body B x) (body B y) → key f x=key f y :=
    fun h=>ref_full (chain (forget a) (chain h (forget b.symm)))
  have suff : key f x=key f y → ProperMaps (body B x) (body B y) :=
    fun h=>a.symm.trans ((ref_proper h).trans b)
  exact ⟨⟨nec,fun h=>forget (suff h)⟩,⟨fun h=>nec (forget h),suff⟩⟩

theorem no_split {A : Type} {B : A→Set (Set Point)} {f : A→Census.Core}
    (old : ∀ i,ProperMaps (Census.coreFamily (f i)) (B i)) (x : A⊕Fin 19) (Y : Set (Set Point))
    (h : Census.FullMaps (body B x) Y) : ProperMaps (body B x) Y := by
  have a:=alignment old x
  apply a.symm.trans
  have g:=chain (forget a) h
  cases e : ref f x with
  | inl c=>rw [e] at g;exact proper_of_fix (Census.core_fixed c) g
  | inr k=>rw [e] at g;exact representative_no_split k Y g

abbrev Physical (X : Set (Set Point)) := ∃ (I : Type) (B : I→Set Triple),PhysicalTiling (length true) B ∧ X=bodyFamily B
private theorem summary {A : Type} {B : A→Set (Set Point)} {f : A→Census.Core}
    (old : ∀ i,ProperMaps (Census.coreFamily (f i)) (B i)) (onto : Function.Surjective f)
    (phys : ∀ i,Physical (B i)) :
    (∀ i,Physical (body B i)) ∧ Nat.card (Quotient (ambient B))=23 ∧ Nat.card (Quotient (proper B))=23 := by
  have sur : Function.Surjective (key f) := by
    intro t;cases t with
    | inl k=>obtain ⟨c,rfl⟩:=Census.core_onto k;obtain ⟨a,rfl⟩:=onto c;exact ⟨.inl a,rfl⟩
    | inr k=>obtain ⟨a,rfl⟩:=label_onto k;exact ⟨.inr a,rfl⟩
  have a : ambient B=Setoid.ker (key f) := Setoid.ext fun x y=>(compare old x y).1
  have b : proper B=Setoid.ker (key f) := Setoid.ext fun x y=>(compare old x y).2
  have card : Nat.card (Quotient (Setoid.ker (key f)))=23 :=
    (Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ sur)).trans (by simp [Key,Census.Key])
  refine ⟨?_,a ▸ card,b ▸ card⟩
  intro i;cases i with
  | inl i=>exact phys i
  | inr i=>exact ⟨_,_,(entry19 i).geometry.physical,literal_family.symm⟩

theorem census_59 :
    (∀ i,Physical (body Census.coreFamily i)) ∧ Nat.card (Census.Core⊕Fin 19)=59 ∧
    Nat.card (Quotient (ambient Census.coreFamily))=23 ∧ Nat.card (Quotient (proper Census.coreFamily))=23 := by
  have h:=summary (f:=id) (fun i=>ProperMaps.refl (Census.coreFamily i)) Function.surjective_id
    (fun i=>show Physical (Census.coreFamily i) from Batch.E15.census_6012.1 (.inl (.inl i)))
  exact ⟨h.1,by simp [Census.Core,E04.FourWords.Settings,E01.Sample],h.2⟩

theorem census_6031 :
    (∀ i,Physical (body Batch.E15.physicalFamily i)) ∧ Nat.card (Batch.E15.Extended⊕Fin 19)=6031 ∧
    Nat.card (Quotient (ambient Batch.E15.physicalFamily))=23 ∧
    Nat.card (Quotient (proper Batch.E15.physicalFamily))=23 := by
  have h:=summary Batch.E15.alignment (fun c=>⟨.inl (.inl c),rfl⟩) Batch.E15.census_6012.1
  exact ⟨h.1,by rw [Nat.card_sum,Batch.E15.census_6012.2.1];simp,h.2⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.ref_full
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.ref_proper
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.compare
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.no_split
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.census_59
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.census_6031
