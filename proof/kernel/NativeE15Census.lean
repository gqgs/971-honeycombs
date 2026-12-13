import NativeE15Index
import NativeE15Words
import NativeNontrivialReaders
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal SquareHex.KleinNearest
open Canonical.ConvexRegions.EndpointMarks
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 250000

def nativeWord (s : Setting) := wordAt (row s) (root s) (target s)
attribute [local irreducible] wordAt groups yes
private theorem setting_ext {s t : Setting} (g : s.1=t.1) (j : row s=row t) (u : root s=root t) : s=t := by
  rcases s with ⟨gs,⟨js,hs⟩,as⟩
  rcases t with ⟨gt,⟨jt,ht⟩,at'⟩
  change gs=gt at g
  change js=jt at j
  cases g
  cases j
  have ab : as=at' := slot_unique gs u
  cases ab
  rfl

theorem presentation_injective : Function.Injective (fun s : Setting=>(row s,nativeWord s)) := by
  intro s t eq
  have j : row s=row t := congrArg (fun p : J×Nat=>p.1) eq
  have mem : row s∈groups t.1 := j.symm ▸ t.2.1.2
  have g : s.1=t.1 := only_group (j:=row s) s.2.1.2 mem
  have k : target s=target t := congrArg labelK g
  have right : yes (row s) (root t) (target s)=true := by rw [j,k];exact positive t
  have hw : nativeWord s=nativeWord t := congrArg (fun p : J×Nat=>p.2) eq
  have adjust : wordAt (row t) (root t) (target t)=wordAt (row s) (root t) (target s) :=
    congrArg₂ (fun r k'=>wordAt r (root t) k') j.symm k.symm
  exact setting_ext g j (roots_distinct (j:=row s) (k:=target s) (u:=root s) (v:=root t) (positive s) right (hw.trans adjust))

theorem settings_exact (j : J) (w : Nat) :
    (∃ k,w∈allowedWords (T (z j)) (table k) (mark k)) ↔ ∃! s : Setting,row s=j ∧ nativeWord s=w := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨u,yes,hw⟩:=(normalized_words j k w).mp h
    obtain ⟨s,r,im,t⟩:=exhaust yes
    have word : nativeWord s=w := (congrArg₃' r im t).trans hw.symm
    exact ⟨s,⟨r,word⟩,fun x hx=>@presentation_injective x s (Prod.ext (hx.1.trans r.symm) (hx.2.trans word.symm))⟩
  · rintro ⟨s,⟨r,hw⟩,_⟩
    subst j;subst w
    exact ⟨target s,(normalized_words (row s) (target s) (nativeWord s)).mpr ⟨root s,positive s,rfl⟩⟩
where
  congrArg₃' {s : Setting} {j u k} (h : row s=j) (i : root s=u) (t : target s=k) :
      nativeWord s=wordAt j u k := by cases h;cases i;cases t;rfl

def validAt (s : Setting) := (realization _ _ _ (positive s) 0).choose
def bodies (s : Setting) := groupFamily (T (z (row s))) 0 (validAt s) (erased (T (z (row s))) (nativeWord s))
theorem body_realized (s : Setting) :
    PhysicalTiling (length true) (region (s:=0) (ok:=validAt s) (erased (T (z (row s))) (nativeWord s))) ∧
    ProperMaps (familyAt (target s) 0) (bodies s) :=
  ⟨(realization _ _ _ (positive s) 0).choose_spec.1,(realization _ _ _ (positive s) 0).choose_spec.2.1⟩

abbrev Extended := Census.Settings 456 ⊕ Setting
def anchor : Extended→Census.Core := Sum.elim (Census.normalized enlarged) (fun s=>.inr (target s))
def physicalFamily : Extended→Set (Set Point) := Sum.elim (Census.family enlarged) bodies
def key (x : Extended) := Census.coreKey (anchor x)
theorem alignment (x : Extended) : ProperMaps (Census.coreFamily (anchor x)) (physicalFamily x) := by
  cases x with
  | inl x=>exact Census.alignment enlarged x
  | inr x=>exact (body_realized x).2

private theorem forget {X Y} (h : ProperMaps X Y) : Census.FullMaps X Y := by obtain ⟨g,eq,_⟩:=h;exact ⟨g,eq⟩
private theorem compose {X Y Z} (a : Census.FullMaps X Y) (b : Census.FullMaps Y Z) : Census.FullMaps X Z := by
  obtain ⟨f,rfl⟩:=a;obtain ⟨g,rfl⟩:=b;exact ⟨g*f,push_mul ..⟩

theorem full_iff (x y : Extended) : Census.FullMaps (physicalFamily x) (physicalFamily y) ↔ key x=key y := by
  constructor
  · intro h;exact (Census.core_iff ..).mp (compose (forget (alignment x)) (compose h (forget (alignment y).symm)))
  · intro h;exact compose (forget (alignment x).symm) (compose ((Census.core_iff ..).mpr h) (forget (alignment y)))

theorem proper_iff (x y : Extended) : ProperMaps (physicalFamily x) (physicalFamily y) ↔ key x=key y := by
  refine ⟨fun h=>(full_iff x y).mp (forget h),fun h=>?_⟩
  exact (alignment x).symm.trans ((proper_of_fix (Census.core_fixed _) ((Census.core_iff ..).mpr h)).trans (alignment y))

def ambient : Setoid Extended where
  r a b := Census.FullMaps (physicalFamily a) (physicalFamily b)
  iseqv := ⟨fun _=>(full_iff ..).mpr rfl,fun h=>(full_iff ..).mpr ((full_iff ..).mp h).symm,
    fun h k=>(full_iff ..).mpr (((full_iff ..).mp h).trans ((full_iff ..).mp k))⟩
def proper : Setoid Extended where
  r a b := ProperMaps (physicalFamily a) (physicalFamily b)
  iseqv := ⟨fun _=>ProperMaps.refl _,ProperMaps.symm,ProperMaps.trans⟩

theorem census_6012 :
    (∀ x : Extended,∃ (I : Type) (B : I→Set Triple),PhysicalTiling (length true) B ∧ physicalFamily x=bodyFamily B) ∧
    Nat.card Extended=6012 ∧ Nat.card (Quotient ambient)=10 ∧ Nat.card (Quotient proper)=10 := by
  have ca : Nat.card (Quotient ambient)=10 := by
    let f : Quotient ambient→Census.Key := Quotient.lift key (fun a b h=>(full_iff a b).mp h)
    have inj : Function.Injective f := by
      intro a b
      induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
          exact fun h=>Quotient.sound ((full_iff a b).mpr h)
    have onto : Function.Surjective f := by
      intro k;obtain ⟨i,rfl⟩:=Census.core_onto k
      exact ⟨Quotient.mk _ (.inl (.inl i)),rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).trans (by simp [Census.Key])
  have eq : proper=ambient := Setoid.ext (fun a b=>(proper_iff a b).trans (full_iff a b).symm)
  refine ⟨?_,?_,ca,eq ▸ ca⟩
  · intro x;cases x with
    | inl a=>exact census_496.1 a
    | inr s=>exact ⟨_,_,(body_realized s).1,literal_family.symm⟩
  · rw [Nat.card_sum,census_496.2.1,setting_count]
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.presentation_injective
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.settings_exact
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.census_6012
