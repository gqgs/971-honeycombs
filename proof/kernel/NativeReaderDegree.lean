import NativeObservableReferences

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal KleinFans Template
noncomputable section
variable {S U : Type*} {T : Table S} {V : Table U} {f : S→U}

def fiberStep (steps : ∀ a r,f (T.next a r)=V.next (f a) r)
    (sourceInv : ∀ a r,T.next (T.next a r) r=a) (targetInv : ∀ b r,V.next (V.next b r) r=b)
    (b : U) (r : I4) : {a:S // f a=b} ≃ {a:S // f a=V.next b r} where
  toFun a := ⟨T.next a.1 r,(steps _ _).trans (congrArg (fun y=>V.next y r) a.2)⟩
  invFun a := ⟨T.next a.1 r,(steps _ _).trans ((congrArg (fun y=>V.next y r) a.2).trans (targetInv b r))⟩
  left_inv a := Subtype.ext (sourceInv a.1 r)
  right_inv a := Subtype.ext (sourceInv a.1 r)

theorem cover_degree [Fintype S] [Fintype U] (steps : ∀ a r,f (T.next a r)=V.next (f a) r)
    (si : ∀ a r,T.next (T.next a r) r=a) (ti : ∀ b r,V.next (V.next b r) r=b)
    (b : U) (connected : ∀ a,∃ w,stateWalk V b w=a) :
    Nat.card S=Nat.card U * Nat.card {a:S // f a=b} := by
  classical
  have walk_eq (u : U) (w : List I4) :
      Nat.card {a:S // f a=u}=Nat.card {a:S // f a=stateWalk V u w} := by
    induction w generalizing u with
    | nil=>rfl
    | cons r w ih=>exact (Nat.card_congr (fiberStep steps si ti u r)).trans (ih _)
  have eq (u : U) : Fintype.card {a:S // f a=u}=Fintype.card {a:S // f a=b} := by
    obtain ⟨w,rfl⟩:=connected u
    simpa only [Nat.card_eq_fintype_card] using (walk_eq b w).symm
  calc
    Nat.card S=Nat.card (Σ t : U,{a:S // f a=t}) := Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = _ := by simp [Nat.card_eq_fintype_card,Fintype.card_sigma,eq,Finset.sum_const,Finset.card_univ]

theorem state_divisibility [Fintype S] {v : Valid true T} {s : S} {m : S→Bool}
    (E : Evidence T s v m) (pk : ∀ a r,Nonempty (Packet true T a r))
    (span : ∀ a,∃ w,stateWalk T s w=a) (k : Fin 2)
    (ambient : ∃ g : GroupOfMotions,push g (groupFamily T s v m)=familyAt k 0) :
    66 ∣ Nat.card S := by
  obtain ⟨R⟩:=(ambient_iff_reader E pk span k (decoder k) (separates k)).mp ambient
  refine ⟨Nat.card {a:S // R.read a=0},?_⟩
  simpa using cover_degree R.step (fun a r=>(v a r).1) (fun a r=>(valid k a r).1) 0
    (fun a=>⟨_,route_ok k a⟩)

theorem excluded_state_sizes {n : Nat} (size : n=22 ∨ n=44 ∨ n=88)
    {A : Table (Fin n)} {v : Valid true A} {s : Fin n} {m : Fin n→Bool}
    (E : Evidence A s v m) (pk : ∀ a r,Nonempty (Packet true A a r))
    (span : ∀ a,∃ w,stateWalk A s w=a) (k : Fin 2) :
    ¬∃ g : GroupOfMotions,push g (groupFamily A s v m)=familyAt k 0 := by
  intro h
  have dv:=state_divisibility E pk span k h
  simp only [Nat.card_fin] at dv
  rcases size with rfl|rfl|rfl <;> revert dv <;> decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.cover_degree
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.state_divisibility
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.excluded_state_sizes
