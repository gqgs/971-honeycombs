import FrontierE07Census
import FrontierLegacyArchive
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal SquareHex.KleinNearest
noncomputable section
private theorem forget {X Y} (h : ProperMaps X Y) : Census.FullMaps X Y := by
  obtain ⟨g,eq,_⟩:=h;exact ⟨g,eq⟩
private theorem chain {X Y Z} (a : Census.FullMaps X Y) (b : Census.FullMaps Y Z) : Census.FullMaps X Z := by
  obtain ⟨f,rfl⟩:=a;obtain ⟨g,rfl⟩:=b;exact ⟨g*f,push_mul ..⟩
private theorem rev {X Y} (h : Census.FullMaps X Y) : Census.FullMaps Y X := by
  obtain ⟨g,rfl⟩:=h;exact ⟨g⁻¹,by rw [←push_mul,inv_mul_cancel,push_one]⟩
theorem legacy_comparison (x : Settings) {Y k} (d : LegacyView Y k) :
    Census.FullMaps (physicalFamily x) Y ↔ absKey x=k := by
  rw [d.physicalEq]
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨b,p,c⟩:=(all_realized x).forces_check (MixedBatch73M0S07.packets x.1)
      d.packet d.symmetric d.walls d.recover h
    have e:=Tests.tree.invariant c (coded x.1).connected d.connected
    have z:=(eval_reader d.decoder (reader_onto d.decoder d.root (language_connected k)) Tests.tree).trans (language_key k)
    exact Fin.ext ((observed x).symm.trans (e.trans z))
  · rintro rfl
    exact readers_transport ((coded x.1).decoder x.2) d.decoder 0 d.root (valid x.1) d.ok d.connected
      (reader_onto d.decoder d.root (language_connected _))

variable {A : Type} {B : A→Set (Set Point)} {f : A→Census.Core}
abbrev UnionSettings (A : Type) := (A⊕Fin 19) ⊕ Settings
def unionFamily (B : A→Set (Set Point)) : UnionSettings A→Set (Set Point) := Sum.elim (Small.body B) physicalFamily
def unionKey (f : A→Census.Core) : UnionSettings A→Code := Sum.elim (fun x=>oldCode (oldNumber (Small.key f x))) absKey
private theorem aligned (old : ∀ i,ProperMaps (Census.coreFamily (f i)) (B i)) (x : A⊕Fin 19) :
    ProperMaps (Small.refBody (oldRef (oldNumber (Small.key f x)))) (Small.body B x) := by
  have h : ProperMaps (Small.refBody (oldRef (oldNumber (Small.key f x)))) (Small.refBody (Small.ref f x)) :=
    Small.ref_proper (number_ref _)
  apply h.trans
  cases x with
  | inl i=>exact old i
  | inr i=>exact (Small.align i).symm
private theorem across (old : ∀ i,ProperMaps (Census.coreFamily (f i)) (B i)) (x : Settings) (y : A⊕Fin 19) :
    Census.FullMaps (physicalFamily x) (Small.body B y) ↔ absKey x=oldCode (oldNumber (Small.key f y)) := by
  have a:=aligned old y
  have h:=legacy_comparison x (oldView (oldNumber (Small.key f y)))
  exact ⟨fun p=>h.mp (chain p (forget a.symm)),fun p=>chain (h.mpr p) (forget a)⟩
theorem union_full (old : ∀ i,ProperMaps (Census.coreFamily (f i)) (B i)) (x y : UnionSettings A) :
    Census.FullMaps (unionFamily B x) (unionFamily B y) ↔ unionKey f x=unionKey f y := by
  rcases x with x|x <;> rcases y with y|y
  · have a:=(Small.compare old x y).1
    refine ⟨fun h=>congrArg (oldCode ∘ oldNumber) (a.mp h),fun h=>a.mpr ?_⟩
    have eq : oldNumber (Small.key f x)=oldNumber (Small.key f y) := Fin.ext (congrArg (fun t : Code=>t.val) h)
    exact (number_ref _).symm.trans ((congrArg (Small.refKey ∘ oldRef) eq).trans (number_ref _))
  · have h:=across old y x
    exact ⟨fun a=>(h.mp (rev a)).symm,fun a=>rev (h.mpr a.symm)⟩
  · exact across old x y
  · have h:=ambient_iff x y
    exact ⟨fun a=>(used x).symm.trans ((congrArg expand (h.mp a)).trans (used y)),fun a=>h.mpr (congrArg compress a)⟩
theorem union_proper (old : ∀ i,ProperMaps (Census.coreFamily (f i)) (B i)) (x y : UnionSettings A) :
    ProperMaps (unionFamily B x) (unionFamily B y) ↔ unionKey f x=unionKey f y := by
  refine ⟨fun h=>(union_full old x y).mp (forget h),fun h=>?_⟩
  have e:=(union_full old x y).mpr h
  rcases x with x|x
  · exact Small.no_split old x _ e
  · exact no_split x _ e
theorem union_onto (onto : Function.Surjective f) : Function.Surjective (unionKey f) := by
  intro k
  have cover : k.val<23 ∨ expand (compress k)=k := (by decide +kernel : ∀ i : Code,i.val<23 ∨ expand (compress i)=i) k
  rcases cover with h|h
  · let i : OldIndex:=⟨k.val,h⟩
    have hit : ∃ x : A⊕Fin 19,Small.ref f x=oldRef i := by
      cases e : oldRef i with
      | inl c=>obtain ⟨a,ha⟩:=onto c;exact ⟨.inl a,congrArg Sum.inl ha⟩
      | inr b=>obtain ⟨a,ha⟩:=Small.label_onto b;exact ⟨.inr a,congrArg Sum.inr ha⟩
    obtain ⟨x,hx⟩:=hit;refine ⟨.inl x,?_⟩
    change oldCode (oldNumber (Small.refKey (Small.ref f x)))=k
    rw [hx,ref_number];rfl
  · refine ⟨.inr (representative (compress k)),?_⟩
    exact (used _).symm.trans ((congrArg expand (representative_key _)).trans h)
def unionAmbient (B : A→Set (Set Point)) : Setoid (UnionSettings A) where
  r x y := Census.FullMaps (unionFamily B x) (unionFamily B y)
  iseqv := ⟨fun _=>⟨1,push_one _⟩,rev,chain⟩
def unionProper (B : A→Set (Set Point)) : Setoid (UnionSettings A) where
  r x y := ProperMaps (unionFamily B x) (unionFamily B y)
  iseqv := ⟨fun _=>ProperMaps.refl _,ProperMaps.symm,ProperMaps.trans⟩
private theorem counts (old : ∀ i,ProperMaps (Census.coreFamily (f i)) (B i)) (onto : Function.Surjective f) :
    Nat.card (Quotient (unionAmbient B))=132 ∧ Nat.card (Quotient (unionProper B))=132 := by
  have a : unionAmbient B=Setoid.ker (unionKey f) := Setoid.ext (union_full old)
  have b : unionProper B=Setoid.ker (unionKey f) := Setoid.ext (union_proper old)
  have n : Nat.card (Quotient (Setoid.ker (unionKey f)))=132 :=
    (Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (union_onto onto))).trans (by simp)
  exact ⟨a ▸ n,b ▸ n⟩
theorem census_551 : (∀ x,Small.Physical (unionFamily Census.coreFamily x)) ∧ Nat.card (UnionSettings Census.Core)=551 ∧
    Nat.card (Quotient (unionAmbient Census.coreFamily))=132 ∧ Nat.card (Quotient (unionProper Census.coreFamily))=132 := by
  refine ⟨?_,?_,counts (f:=id) (fun i=>ProperMaps.refl (Census.coreFamily i)) Function.surjective_id⟩
  · rintro (x|x)
    · exact Small.census_59.1 x
    · exact all_physical x
  · rw [UnionSettings,Nat.card_sum,Small.census_59.2.1,size_492]
theorem census_6523 : (∀ x,Small.Physical (unionFamily Batch.E15.physicalFamily x)) ∧ Nat.card (UnionSettings Batch.E15.Extended)=6523 ∧
    Nat.card (Quotient (unionAmbient Batch.E15.physicalFamily))=132 ∧ Nat.card (Quotient (unionProper Batch.E15.physicalFamily))=132 := by
  refine ⟨?_,?_,counts Batch.E15.alignment (fun c=>⟨.inl (.inl c),rfl⟩)⟩
  · rintro (x|x)
    · exact Small.census_6031.1 x
    · exact all_physical x
  · rw [UnionSettings,Nat.card_sum,Small.census_6031.2.1,size_492]
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.legacy_comparison
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.union_full
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.union_proper
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.union_onto
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.census_551
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.census_6523
