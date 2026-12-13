import TwinPositive
import TwinOrbitBounds
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
open Set _root_.Census _root_.Census.Geometry Canonical
theorem congruent (x y : Settings) :
    (Census.FullMaps (bodies x) (bodies y) ↔ label x=label y) ∧ (ProperMaps (bodies x) (bodies y) ↔ label x=label y) := by
  have forward : test x y → label x=label y := by
    rcases x with i|i <;> rcases y with j|j
    · exact sound137x137 i j
    · exact sound137x139 i j
    · exact fun h=>(sound137x139 j i h).symm
    · exact sound139x139 i j
  have back (eq : label x=label y) : ProperMaps (bodies x) (bodies y) :=
    (alignment x).symm.trans (eq.symm ▸ alignment y)
  constructor
  · exact ⟨fun h=>forward ((full_iff x y).mp h),fun e=>by obtain ⟨g,h,_⟩:=back e;exact ⟨g,h⟩⟩
  · exact ⟨fun h=>forward ((proper_iff x y).mp h),back⟩
def ambient {I : Type} (f : I→Settings) : Setoid I where
  r x y:=Census.FullMaps (bodies (f x)) (bodies (f y))
  iseqv:=by
    constructor
    · exact fun _=>⟨1,push_one _⟩
    · rintro x y ⟨g,h⟩;exact ⟨g⁻¹,by rw [←h,←push_mul,inv_mul_cancel,push_one]⟩
    · rintro x y z ⟨g,h⟩ ⟨k,r⟩;exact ⟨k*g,by rw [push_mul,h,r]⟩
def oriented {I : Type} (f : I→Settings) : Setoid I where
  r x y:=ProperMaps (bodies (f x)) (bodies (f y))
  iseqv:=⟨fun _=>ProperMaps.refl _,ProperMaps.symm,ProperMaps.trans⟩
private theorem count {I K : Type} (f : I→Settings) (key : I→K) (sur : Function.Surjective key)
    (eq : ∀ x y,label (f x)=label (f y) ↔ key x=key y) :
    Nat.card (Quotient (ambient f))=Nat.card K ∧ Nat.card (Quotient (oriented f))=Nat.card K := by
  have a : ambient f=Setoid.ker key:=Setoid.ext fun x y=>((congruent (f x) (f y)).1).trans (eq x y)
  have b : oriented f=Setoid.ker key:=Setoid.ext fun x y=>((congruent (f x) (f y)).2).trans (eq x y)
  have h:=Nat.card_congr (Setoid.quotientKerEquivOfSurjective key sur)
  exact ⟨a ▸ h,b ▸ h⟩
theorem census_1674 : (∀ x,Small.Physical (bodies x)) ∧ Nat.card Settings=1674 ∧
    Nat.card (Quotient (ambient id))=837 ∧ Nat.card (Quotient (oriented id))=837 := by
  refine ⟨realized,presentations,?_⟩
  simpa using count id label (fun k=>⟨rep k,label_rep k⟩) (fun _ _=>Iff.rfl)
theorem census_row137 : Nat.card (Quotient (ambient Sum.inl))=423 ∧ Nat.card (Quotient (oriented Sum.inl))=423 := by
  have e (x y : Fin 837) : label (.inl x)=label (.inl y) ↔ inner137 x=inner137 y := by
    change key137 x=key137 y ↔ _
    rw [←factor137 x,←factor137 y];exact inject137.eq_iff
  simpa using count Sum.inl inner137 onto137 e
theorem census_row139 : Nat.card (Quotient (ambient Sum.inr))=423 ∧ Nat.card (Quotient (oriented Sum.inr))=423 := by
  have e (x y : Fin 837) : label (.inr x)=label (.inr y) ↔ inner139 x=inner139 y := by
    change key139 x=key139 y ↔ _
    rw [←factor139 x,←factor139 y];exact inject139.eq_iff
  simpa using count Sum.inr inner139 onto139 e
def both : Set Code := {k | (∃ i,key137 i=k) ∧ (∃ j,key139 j=k)}
def shared (j : Fin 9) : Code := embed139 ⟨j.val,by omega⟩
theorem shared_injective : Function.Injective shared := fun _ _ h=>Fin.ext (congrArg (fun z : Fin 423=>z.val) (inject139 h))
theorem shared_range : Set.range shared=both := by
  have left (k : Code) : (∃ i,key137 i=k) ↔ k.val<423 := by
    have val : ∀ i : Fin 423,(embed137 i).val=i.val := by decide +kernel
    constructor
    · rintro ⟨i,rfl⟩;rw [←factor137 i,val];exact (inner137 i).isLt
    · intro hk
      let t : Fin 423:=⟨k.val,hk⟩
      obtain ⟨i,hi⟩:=onto137 t
      exact ⟨i,Fin.ext (by rw [←factor137 i,hi,val])⟩
  have small : ∀ i : Fin 423,(embed139 i).val<423 ↔ i.val<9 := by decide +kernel
  ext k
  constructor
  · rintro ⟨j,rfl⟩
    let i : Fin 423:=⟨j.val,by omega⟩
    obtain ⟨t,ht⟩:=onto139 i
    exact ⟨(left _).mpr ((small i).mpr j.isLt),t,(factor139 t).symm.trans (congrArg embed139 ht)⟩
  · rintro ⟨h,⟨i,rfl⟩⟩;let t:=inner139 i
    have limit : (embed139 t).val<423 := by rw [factor139];exact (left _).mp h
    exact ⟨⟨t.val,(small t).mp limit⟩,factor139 i⟩
theorem shared_count : Nat.card both=9 := by
  rw [←shared_range]
  simpa using (Nat.card_congr (Equiv.ofInjective shared shared_injective)).symm
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.congruent
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.census_1674
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.census_row137
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.census_row139
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.shared_count
