import MarkedNativeEvidence
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set Census Census.Geometry Canonical KleinFans Template Internal MaterialCloud
noncomputable section
variable {S U : Type*} {T : Table S} {V : Table U} {m : S→Bool} {n : U→Bool}
variable {k : Nat} {D : Book k} {P : Points U k}

/-- Only ranks allowed inside a grouped cell must commute. -/
theorem pull_closure (f : S→U) (tags : ∀ a,T.tag a=V.tag (f a)) (bits : ∀ a,m a=n (f a))
    (steps : ∀ a r,r≠3 ∨ m a=true → f (T.next a r)=V.next (f a) r)
    (c : P.Check D V n (code true V)) : (P.pull f).Check D T m (code true T) := by
  refine ⟨fun a j=>c.1 (f a) j,?_⟩
  intro a r allow
  have go := steps a r allow
  have e : code true T a r=code true V (f a) r := by simp only [code,tags,go]
  change ∀ i : Fin (P.size (f (T.next a r))),∃ h : P.back (f a) r i.val < P.size (f a),
    D.target (P.read (f (T.next a r)) i) (code true T a r)=(P.read (f a) ⟨_,h⟩).val
  rw [go,e]
  exact c.2 (f a) r (allow.imp_right (fun h=>(bits a).symm.trans h))

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.pull_closure
