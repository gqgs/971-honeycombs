import E04EightProperClasses

namespace SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
open Set Census Census.Geometry SquareHex.NativeSites SquareHex.KleinNearest Canonical KleinFans Template Internal
noncomputable section
variable {S U : Type*} {T : Table S} {W : Table U} {m : S→Bool} {n : U→Bool} {k : Nat}
variable {D : Book k} {P : Points U k}

/-- Relabel an existing finite list of material points at each root. The back
indices still require a closure check on the new table. -/
def Points.pull (Q : Points U k) (f : S→U) : Points S k where
  size a := Q.size (f a)
  read a := Q.read (f a)
  site a := Q.site (f a)
  back a := Q.back (f a)

theorem pull_section (f : S→U) (tags : ∀ a,T.tag a=W.tag (f a)) (bits : ∀ a,m a=n (f a))
    (test : SectionCheck P D true W n) : SectionCheck (P.pull f) D true T m := by
  constructor
  · intro a
    change ∀ p : ModelIndex (shape (T.tag a)),∃ i,Matches (T.tag a) (D.vec (P.read (f a) i)) p
    rw [tags];exact test.1 _
  · intro a off i
    change _ ∨ ∃ p,Matches (T.tag a) (D.vec (P.read (f a) i)) p
    rw [tags];exact test.2 _ ((bits _).symm.trans off) i

theorem pull_spheres (f : S→U) (tags : ∀ a,T.tag a=W.tag (f a))
    (test : SphereCheck P D true W) : SphereCheck (P.pull f) D true T := by
  intro a i
  change _ ∨ ∃ p,Matches (T.tag a) (D.vec (P.read (f a) i)) p
  rw [tags];exact test _ i

variable [Fintype S] {s : S} {ok : Valid true T}

theorem seed_of_intact (pk : ∀ a r,Nonempty (Packet true T a r)) (Q : S→Prop)
    (off : ∀ a,Q a → m a=false) (stay : ∀ a r,Q a → r≠3 → Q (T.next a r))
    (x : FlagLabel T s ok) (hx : Q x.val.1) :
    ∃ (u : FlagLabel T s ok) (q : Point),q∈corners (groupedBody m u) := by
  have agree:=component_agreement (n:=fun _=>false) Q off
    (fun a r h allow=>stay a r h (allow.resolve_right (by rw [off _ h];decide))) x hx
  refine ⟨x,corner 0 x,?_⟩
  rw [agree.2,unmarked_model pk (fun _=>rfl),(AtomicPhysical.atom_recovered x).1];exact vertex_site x

end
end SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.pull_section
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.pull_spheres
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.seed_of_intact
