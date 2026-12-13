import SevenEntry00
import SevenEntry01
import SevenEntry02
import SevenEntry03
import SevenEntry04
import SevenEntry05
import SevenEntry06
import SevenEntry07
import SevenEntry08
import SevenEntry09
import SevenEntry10
import SevenEntry11
import SevenEntry12
import SevenEntry13
import SevenEntry14
import SevenEntry15
import SevenEntry16
import SevenEntry17
import SevenSeparate0
import SevenSeparate1
import SevenSeparate2
import SevenSeparate3
import SevenSeparate4
import SevenAlign00
import SevenAlign04
import SevenAlign06
import SevenAlign07
import SevenAlign08
import SevenAlign09
import SevenAlign11
import SevenAlign12
import SevenAlign13
import SevenAlign14
import SevenAlign15
import SevenAlign16
import SevenAlign17
import SevenMirror1
import SevenMirror2
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal SquareHex.KleinNearest
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
abbrev Reference := Small.Reference ⊕ Fin 5
abbrev Key := Small.Key ⊕ Fin 5
def entry : Fin 18→Model := ![X00.model,X01.model,X02.model,X03.model,X04.model,X05.model,X06.model,X07.model,X08.model,X09.model,X10.model,X11.model,X12.model,X13.model,X14.model,X15.model,X16.model,X17.model]
def archive : Fin 18→ArchiveSetting := ![⟨88,0,H7R1.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 0).1,7,1,0⟩,⟨88,0,H7R1.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 0).1,7,1,32⟩,⟨88,0,H7R1.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 0).1,7,1,64⟩,⟨88,0,H7R1.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 0).1,7,1,96⟩,⟨88,0,H7R1.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 0).1,7,1,8192⟩,⟨88,0,H7R1.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 0).1,7,1,8224⟩,⟨88,0,H7R1.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 0).1,7,1,32768⟩,⟨88,0,H7R1.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 0).1,7,1,32832⟩,⟨88,0,H7R1.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 0).1,7,1,40960⟩,⟨88,0,H7R2.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 1).1,7,2,0⟩,⟨88,0,H7R2.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 1).1,7,2,16⟩,⟨88,0,H7R2.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 1).1,7,2,32⟩,⟨88,0,H7R2.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 1).1,7,2,48⟩,⟨88,0,H7R2.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 1).1,7,2,4096⟩,⟨88,0,H7R2.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 1).1,7,2,4128⟩,⟨88,0,H7R2.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 1).1,7,2,8192⟩,⟨88,0,H7R2.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 1).1,7,2,8208⟩,⟨88,0,H7R2.archived,(MixedBatch73M0S07W1N2Cols.firstRanks 1).1,7,2,12288⟩]
theorem binding (i : Fin 18) : (entry i).family=(archive i).family := by
  fin_cases i
  exact X00.archive_family
  exact X01.archive_family
  exact X02.archive_family
  exact X03.archive_family
  exact X04.archive_family
  exact X05.archive_family
  exact X06.archive_family
  exact X07.archive_family
  exact X08.archive_family
  exact X09.archive_family
  exact X10.archive_family
  exact X11.archive_family
  exact X12.archive_family
  exact X13.archive_family
  exact X14.archive_family
  exact X15.archive_family
  exact X16.archive_family
  exact X17.archive_family
theorem unique_ids : Function.Injective (fun i=>((archive i).row,(archive i).word)) := by
  intro a b;exact (by decide +kernel : ∀ i j,((archive i).row,(archive i).word)=((archive j).row,(archive j).word) → i=j) a b
def anchor : Fin 18→Reference := ![.inl (.inl (.inl (.inl (.inl 0)))),.inr 0,.inr 1,.inr 2,.inr 1,.inr 3,.inr 0,.inr 3,.inr 2,.inl (.inl (.inl (.inl (.inl 0)))),.inr 4,.inr 4,.inl (.inl (.inl (.inl (.inl 2)))),.inr 4,.inl (.inr 3),.inr 4,.inl (.inr 3),.inl (.inl (.inl (.inl (.inl 2))))]
def referenceBody : Reference→Set (Set Point) := Sum.elim Small.refBody (fun i=>(newRep i).family)
def referenceKey : Reference→Key := Sum.map Small.refKey id
theorem aligned (i : Fin 18) : ProperMaps (entry i).family (referenceBody (anchor i)) := by
  fin_cases i
  exact A00.align
  exact ProperMaps.refl _
  exact ProperMaps.refl _
  exact ProperMaps.refl _
  exact A04.align
  exact ProperMaps.refl _
  exact A06.align
  exact A07.align
  exact A08.align
  exact A09.align
  exact ProperMaps.refl _
  exact A11.align
  exact A12.align
  exact A13.align
  exact A14.align
  exact A15.align
  exact A16.align
  exact A17.align
theorem outside (k : Fin 5) (r : Small.Reference) : ¬Census.FullMaps (newRep k).family (Small.refBody r) := by
  fin_cases k
  exact outside0 r
  exact outside1 r
  exact outside2 r
  exact outside3 r
  exact outside4 r
theorem apart (a b : Fin 5) (ne : a≠b) : ¬Census.FullMaps (newRep a).family (newRep b).family := by
  fin_cases a
  exact apart0 b ne
  exact apart1 b ne
  exact apart2 b ne
  exact apart3 b ne
  exact apart4 b ne
theorem mirror (a : Fin 5) (Z : Set (Set Point)) (h : Census.FullMaps (newRep a).family Z) : ProperMaps (newRep a).family Z := by
  fin_cases a
  exact M1.no_split X01.mask Z h
  exact M1.no_split X02.mask Z h
  exact M1.no_split X03.mask Z h
  exact M1.no_split X05.mask Z h
  exact M2.no_split X10.mask Z h
private theorem forget {X Y} (h : ProperMaps X Y) : Census.FullMaps X Y := by obtain ⟨g,eq,_⟩:=h;exact ⟨g,eq⟩
private theorem chain {X Y Z} (a : Census.FullMaps X Y) (b : Census.FullMaps Y Z) : Census.FullMaps X Z := by
  obtain ⟨f,rfl⟩:=a;obtain ⟨g,rfl⟩:=b;exact ⟨g*f,push_mul ..⟩
private theorem reverse {X Y} (h : Census.FullMaps X Y) : Census.FullMaps Y X := by
  obtain ⟨f,rfl⟩:=h;exact ⟨f⁻¹,by rw [←push_mul,inv_mul_cancel,push_one]⟩
theorem reference_full {x y : Reference} (h : Census.FullMaps (referenceBody x) (referenceBody y)) : referenceKey x=referenceKey y := by
  cases x with
  | inl x=>
    cases y with
    | inl y=>exact congrArg Sum.inl (Small.ref_full h)
    | inr y=>exact (outside y x (reverse h)).elim
  | inr x=>
    cases y with
    | inl y=>exact (outside x y h).elim
    | inr y=>exact congrArg Sum.inr (by by_contra ne;exact apart x y ne h : x=y)
theorem reference_proper {x y : Reference} (h : referenceKey x=referenceKey y) : ProperMaps (referenceBody x) (referenceBody y) := by
  cases x with
  | inl x=>
    cases y with
    | inl y=>exact Small.ref_proper (Sum.inl.inj h)
    | inr y=>cases h
  | inr x=>
    cases y with
    | inl y=>cases h
    | inr y=>have same : x=y:=Sum.inr.inj h;subst y;exact ProperMaps.refl _
abbrev Settings := (Census.Core ⊕ Fin 19) ⊕ Fin 18
def physicalFamily : Settings→Set (Set Point) := Sum.elim (Small.body Census.coreFamily) (fun i=>(archive i).family)
def reference : Settings→Reference := Sum.elim (fun i=>.inl (Small.ref id i)) anchor
def classKey (x : Settings) := referenceKey (reference x)
theorem transports (x : Settings) : ProperMaps (physicalFamily x) (referenceBody (reference x)) := by
  rcases x with (c|i)|j
  · exact ProperMaps.refl _
  · exact Small.align i
  · change ProperMaps (archive j).family (referenceBody (anchor j));rw [←binding];exact aligned j
theorem comparisons (x y : Settings) :
    (Census.FullMaps (physicalFamily x) (physicalFamily y) ↔ classKey x=classKey y) ∧
    (ProperMaps (physicalFamily x) (physicalFamily y) ↔ classKey x=classKey y) := by
  have a:=transports x;have b:=transports y
  have n : Census.FullMaps (physicalFamily x) (physicalFamily y) → classKey x=classKey y :=
    fun h=>reference_full (chain (forget a.symm) (chain h (forget b)))
  have s : classKey x=classKey y → ProperMaps (physicalFamily x) (physicalFamily y) :=
    fun h=>a.trans ((reference_proper h).trans b.symm)
  exact ⟨⟨n,fun h=>forget (s h)⟩,⟨fun h=>n (forget h),s⟩⟩
def ambient : Setoid Settings where
  r x y := Census.FullMaps (physicalFamily x) (physicalFamily y)
  iseqv := ⟨fun _=>⟨1,push_one _⟩,reverse,chain⟩
def proper : Setoid Settings where
  r x y := ProperMaps (physicalFamily x) (physicalFamily y)
  iseqv := ⟨fun _=>ProperMaps.refl _,ProperMaps.symm,ProperMaps.trans⟩
theorem no_split (x : Settings) (Y : Set (Set Point)) (h : Census.FullMaps (physicalFamily x) Y) : ProperMaps (physicalFamily x) Y := by
  rcases x with x|i
  · exact Small.no_split (f:=id) (fun j=>ProperMaps.refl (Census.coreFamily j)) x Y h
  · let a:=transports (.inr i)
    apply a.trans
    have g:=chain (forget a.symm) h
    change Census.FullMaps (referenceBody (anchor i)) Y at g
    change ProperMaps (referenceBody (anchor i)) Y
    cases e : anchor i with
    | inr k=>rw [e] at g;exact mirror k Y g
    | inl r=>
      rw [e] at g
      cases r with
      | inl c=>exact proper_of_fix (Census.core_fixed c) g
      | inr k=>exact Small.representative_no_split k Y g
theorem census_77 :
    (∀ i,Small.Physical (physicalFamily i)) ∧ Nat.card Settings=77 ∧
    Nat.card (Quotient ambient)=28 ∧ Nat.card (Quotient proper)=28 := by
  have sur : Function.Surjective classKey := by
    intro k;rcases k with (c|i)|j
    · obtain ⟨a,rfl⟩:=Census.core_onto c;exact ⟨.inl (.inl a),rfl⟩
    · obtain ⟨a,e⟩:=Small.label_onto i;exact ⟨.inl (.inr a),congrArg (fun v : Fin 13=>(Sum.inl (Sum.inr v) : Key)) e⟩
    · fin_cases j
      exact ⟨.inr 1,rfl⟩
      exact ⟨.inr 2,rfl⟩
      exact ⟨.inr 3,rfl⟩
      exact ⟨.inr 5,rfl⟩
      exact ⟨.inr 10,rfl⟩
  have ca : ambient=Setoid.ker classKey := Setoid.ext fun x y=>(comparisons x y).1
  have cp : proper=Setoid.ker classKey := Setoid.ext fun x y=>(comparisons x y).2
  have card : Nat.card (Quotient (Setoid.ker classKey))=28 :=
    (Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ sur)).trans (by simp [Key,Small.Key,Census.Key])
  refine ⟨?_,?_,ca ▸ card,cp ▸ card⟩
  · intro i;cases i with
    | inl x=>exact Small.census_59.1 x
    | inr x=>rw [show physicalFamily (.inr x)=(archive x).family from rfl,←binding];exact ⟨_,_,(entry x).geometry.physical,literal_family.symm⟩
  · rw [Nat.card_sum,Small.census_59.2.1];simp
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.binding
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.unique_ids
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.aligned
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.reference_full
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.comparisons
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.no_split
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.census_77
