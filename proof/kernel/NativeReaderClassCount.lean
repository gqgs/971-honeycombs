import NativeReaderCertificate

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Census
open Set _root_.Census _root_.Census.Geometry Canonical Internal SquareHex.KleinNearest
open SquareHex.E01Mass.Centered.Seams
noncomputable section
set_option maxRecDepth 65536

abbrev Core := E04.FourWords.Settings ⊕ Fin 2
abbrev Key := (Fin 4 ⊕ Fin 4) ⊕ Fin 2
def coreFamily : Core→Set (Set Point) := Sum.elim E04.FourWords.settingFamily (fun i=>familyAt i 0)
def coreKey : Core→Key := Sum.map E04.FourWords.classKey id
abbrev FullMaps (X Y : Set (Set Point)) := ∃ g : GroupOfMotions,push g X=Y
private theorem full_trans {X Y Z} (h : FullMaps X Y) (k : FullMaps Y Z) : FullMaps X Z := by
  obtain ⟨f,rfl⟩:=h;obtain ⟨g,rfl⟩:=k;exact ⟨g*f,push_mul ..⟩
private theorem forget {X Y} (h : ProperMaps X Y) : FullMaps X Y := by
  obtain ⟨g,eq,_⟩:=h;exact ⟨g,eq⟩

theorem core_iff (i j : Core) : FullMaps (coreFamily i) (coreFamily j) ↔ coreKey i=coreKey j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa [FullMaps,coreKey,coreFamily] using E04.FourWords.setting_iff i j
    | inr j =>
      constructor
      · rintro ⟨g,h⟩;apply False.elim;apply disjoint_old j i g⁻¹
        change push g⁻¹ (coreFamily (.inr j))=coreFamily (.inl i)
        rw [←h,←push_mul,inv_mul_cancel,push_one]
      · intro h;cases h
  | inr i =>
    cases j with
    | inl j =>
      constructor
      · rintro ⟨g,h⟩;exact False.elim (disjoint_old i j g h)
      · intro h;cases h
    | inr j => simpa [FullMaps,coreKey,coreFamily] using two_iff i j

theorem core_fixed (i : Core) : push RankTwo.turn (coreFamily i)=coreFamily i := by
  cases i with
  | inl i => exact (E04.FourWords.reversing_symmetry i).1
  | inr i => exact turn_fixes i

theorem core_onto : Function.Surjective coreKey := by
  intro k;cases k with
  | inr i=>exact ⟨.inr i,rfl⟩
  | inl k=>
    cases k with
    | inr i=>exact ⟨.inl (.inr i),rfl⟩
    | inl i=>
      refine ⟨.inl (.inl (.inl ((![0,2,7,10] : Fin 4→Fin 14) i))),?_⟩
      change Sum.inl (Sum.inl (Language.label ((![0,2,7,10] : Fin 4→Fin 14) i)))=Sum.inl (Sum.inl i)
      fin_cases i <;> decide +kernel

theorem entry_recovered (e : Entry) :
    allRecovered (e.candidate.family e.checked e.root)=
      modelFamily (table e.candidate.target) ((e.candidate.reading e.checked).read e.root) (valid e.candidate.target) := by
  have eq:=reader_root_family (e.candidate.reading e.checked) e.root
    (e.candidate.valid e.checked) (valid e.candidate.target)
  exact (congrArg allRecovered eq).trans (realized _ _).intrinsic

abbrev Settings (n : Nat) := Core ⊕ Fin n
variable {n : Nat}
def normalized (entries : Fin n→Entry) : Settings n→Core :=
  Sum.elim id (fun i=>.inr (entries i).candidate.target)
def family (entries : Fin n→Entry) : Settings n→Set (Set Point) :=
  Sum.elim coreFamily (fun i=>(entries i).candidate.family (entries i).checked (entries i).root)
def label (entries : Fin n→Entry) (k : Settings n) := coreKey (normalized entries k)

theorem alignment (entries : Fin n→Entry) (k : Settings n) :
    ProperMaps (coreFamily (normalized entries k)) (family entries k) := by
  cases k with
  | inl i=>exact ProperMaps.refl _
  | inr i=>exact (entries i).candidate.proper_alignment (entries i).checked (entries i).root

theorem full_iff (entries : Fin n→Entry) (a b : Settings n) :
    FullMaps (family entries a) (family entries b) ↔ label entries a=label entries b := by
  constructor
  · intro h;exact (core_iff ..).mp (full_trans (forget (alignment entries a)) (full_trans h (forget (alignment entries b).symm)))
  · intro eq
    exact full_trans (forget (alignment entries a).symm) (full_trans ((core_iff ..).mpr eq) (forget (alignment entries b)))

theorem proper_iff (entries : Fin n→Entry) (a b : Settings n) :
    ProperMaps (family entries a) (family entries b) ↔ label entries a=label entries b := by
  refine ⟨fun h=>(full_iff entries a b).mp (forget h),fun eq=>?_⟩
  have middle:=proper_of_fix (core_fixed _) ((core_iff ..).mpr eq)
  exact (alignment entries a).symm.trans (middle.trans (alignment entries b))

def ambient (entries : Fin n→Entry) : Setoid (Settings n) where
  r a b := FullMaps (family entries a) (family entries b)
  iseqv := ⟨fun _=>(full_iff ..).mpr rfl,fun h=>(full_iff ..).mpr ((full_iff ..).mp h).symm,
    fun h k=>(full_iff ..).mpr (((full_iff ..).mp h).trans ((full_iff ..).mp k))⟩
def proper (entries : Fin n→Entry) : Setoid (Settings n) where
  r a b := ProperMaps (family entries a) (family entries b)
  iseqv := ⟨fun _=>ProperMaps.refl _,ProperMaps.symm,ProperMaps.trans⟩

theorem equal_setoids (entries : Fin n→Entry) : proper entries=ambient entries :=
  Setoid.ext fun a b=>(proper_iff entries a b).trans (full_iff entries a b).symm

theorem realized_count (entries : Fin n→Entry) :
    (∀ k : Settings n, ∃ (I : Type) (B : I→Set Triple),
      PhysicalTiling (length true) B ∧ family entries k=bodyFamily B) ∧
    Nat.card (Settings n)=40+n ∧ Nat.card (Quotient (ambient entries))=10 ∧ Nat.card (Quotient (proper entries))=10 := by
  have count : Nat.card (Quotient (ambient entries))=10 := by
    let f : Quotient (ambient entries)→Key := Quotient.lift (label entries) (fun a b h=>(full_iff entries a b).mp h)
    have inj : Function.Injective f := by
      intro a b
      induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
          exact fun h=>Quotient.sound ((full_iff entries a b).mpr h)
    have onto : Function.Surjective f := by
      intro k;obtain ⟨i,rfl⟩:=core_onto k;exact ⟨Quotient.mk _ (.inl i),rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).trans (by simp [Key])
  refine ⟨?_,by simp [Settings,Core,E04.FourWords.Settings,E01.Sample],count,equal_setoids entries ▸ count⟩
  intro k;cases k with
  | inl c=>
    cases c with
    | inl i=>exact E04.FourWords.thirty_eight_realized_eight_classes.1 i
    | inr i=>exact ⟨_,_,(realized i 0).physical,literal_family.symm⟩
  | inr i=>exact ⟨_,_,(entries i).candidate.physical (entries i).checked (entries i).root,literal_family.symm⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Census
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Census.core_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Census.entry_recovered
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Census.full_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Census.proper_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Census.realized_count
