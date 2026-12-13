import NativeDevelopedWallBank

namespace SquareHex.MixedMoves.Marked.NativeWalls
open Template KleinFans
set_option autoImplicit false
noncomputable section

structure Dictionary (k : Nat) where
  vec : Fin k→Col
  signs : Fin k→I4→Bool
  move : Fin k→Fin 22→Nat

def Dictionary.Correct {k : Nat} (D : Dictionary k) (b : Bool) :=
  (∀ i t,D.signs i t=true → Side b t (D.vec i)) ∧
  ∀ i e,(h : D.move i e<k) → Pull b e (D.vec i) (D.vec ⟨_,h⟩)

structure Indices (S : Type*) (k : Nat) where
  size : S→Nat
  entry : (a : S)→Fin (size a)→Fin k
  seed : S→Nat
  step : (a : S)→Fin (size a)→I4→Nat

def Indices.bank {S : Type*} {k : Nat} (L : Indices S k) (D : Dictionary k) (scale : Nat) : Bank S :=
  ⟨L.size,fun a i=>D.vec (L.entry a i),L.seed,L.step,scale⟩

def Indices.Check {S : Type*} {k : Nat} (L : Indices S k) (D : Dictionary k)
    (T : Table S) (m : S→Bool) (base : Fin k) (letter : S→I4→Fin 22) : Prop :=
  (∀ a,m a=false → ∃ h : L.seed a<L.size a,L.entry a ⟨_,h⟩=base) ∧
  (∀ a i,D.signs (L.entry a i) (T.tag a)=true) ∧
  ∀ a i r,r≠3 ∨ m a=true → ∃ h : L.step a i r<L.size (T.next a r),
    D.move (L.entry a i) (letter a r)=(L.entry (T.next a r) ⟨_,h⟩).val

instance {S : Type*} [Fintype S] {k : Nat} (L : Indices S k) (D : Dictionary k)
    (T : Table S) (m : S→Bool) (base : Fin k) (letter : S→I4→Fin 22) :
    Decidable (L.Check D T m base letter) := by unfold Indices.Check;infer_instance

theorem Indices.certified {S : Type*} {k : Nat} (L : Indices S k) {D : Dictionary k}
    {b : Bool} (ar : D.Correct b) {T : Table S} {m : S→Bool} {base : Fin k} {scale : Nat}
    (pos : 0<scale) (root : ∀ t,D.vec base=wallCode scale t) {letter : S→I4→Fin 22}
    (codes : ∀ a r,letter a r=code b T a r) (c : L.Check D T m base letter) :
    (L.bank D scale).Check b T m := by
  refine ⟨pos,?_,fun a i=>ar.1 _ _ (c.2.1 a i),?_⟩
  · intro a ha
    obtain ⟨h,e⟩:=c.1 a ha
    exact ⟨h,fun j=>congrFun ((congrArg D.vec e).trans (root (T.tag a))) j⟩
  · intro a i r allow
    obtain ⟨h,e⟩:=c.2.2 a i r allow
    let target:=L.entry (T.next a r) ⟨_,h⟩
    have eq : D.move (L.entry a i) (letter a r)=target.val := e
    have bound : D.move (L.entry a i) (letter a r)<k := eq ▸ target.isLt
    have proof:=ar.2 (L.entry a i) (letter a r) bound
    rw [←codes]
    refine ⟨h,?_⟩
    change Pull b (letter a r) (D.vec (L.entry a i)) (D.vec target)
    rw [←show (⟨_,bound⟩ : Fin k)=target from Fin.ext eq]
    exact proof
end
end SquareHex.MixedMoves.Marked.NativeWalls
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.Indices.certified
