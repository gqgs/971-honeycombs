import NativeComponentAssembly
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set _root_.Census _root_.Census.Geometry Canonical KleinFans Template Internal MaterialCloud SquareHex.KleinNearest
noncomputable section

/-- A map of the moves inside a physical cell, including its erased faces. -/
structure InternalMap {S U : Type} (T : Table S) (V : Table U) (m : S→Bool) (n : U→Bool) where
  read : S→U
  tags : ∀ a,T.tag a=V.tag (read a)
  bits : ∀ a,m a=n (read a)
  steps : ∀ a r,r≠3 ∨ m a=true → read (T.next a r)=V.next (read a) r

def InternalMap.comp {S U Z : Type} {T : Table S} {V : Table U} {W : Table Z}
    {m n b} (f : InternalMap T V m n) (g : InternalMap V W n b) : InternalMap T W m b where
  read := g.read ∘ f.read
  tags a := (f.tags a).trans (g.tags _)
  bits a := (f.bits a).trans (g.bits _)
  steps a r h := by
    change g.read (f.read (T.next a r))=_
    rw [f.steps a r h]
    exact g.steps _ r (h.imp_right (fun e=>(f.bits a).symm.trans e))

abbrev HasCorner {S : Type} {T : Table S} (s : S) (v : Valid true T) (z : S→Bool) :=
  ∃ (u : FlagLabel T s v) (q : Point),q∈corners (groupedBody z u)

/-- Any physical packet reading this material admits the literal retained sections.
The corner hypotheses concern suberasures of its own word. -/
structure MaterialLaw {U : Type} (V : Table U) (n : U→Bool) : Prop where
  certify : ∀ {S : Type} [Fintype S] {T : Table S} {s : S} {v : Valid true T} {m : S→Bool},
    InternalMap T V m n → (∀ a r,Nonempty (Packet true T a r)) →
    erasedSymmetric (V:=T) m → (∀ z : S→Bool,(∀ a,z a=true → m a=true) → HasCorner s v z) →
    ∀ a,(∀ t,∃ w,PathVertices.walkAway T t w=a) → SectionEvidence T s v m

theorem law_of_points {U : Type} {V : Table U} {n : U→Bool}
    {k : Nat} {D : Book k} {P : Points U k} (arith : D.Correct true)
    (check : P.Check D V n (code true V)) (sections : SectionCheck P D true V n)
    (spheres : SphereCheck P D true V) : MaterialLaw V n := by
  constructor
  intro S inst T s v m f pk sym seed a routes
  exact sections_of_reader pk f.read f.tags f.bits f.steps arith check sections spheres
    sym (seed m (fun _=>id)) a routes

def slice {U J : Type} [DecidableEq J] (part : U→J) (n : U→Bool) (j : J) (a : U) :=
  if part a=j then n a else false

private theorem slice_le {U J : Type} [DecidableEq J] (part : U→J) (n : U→Bool) (j : J) (a : U) :
    slice part n j a=true → n a=true := by by_cases h : part a=j <;> simp [slice,h]

/-- Assemble arbitrarily many previously checked point tables. Closure is needed
only across internal moves. Crossings of retained faces may switch tables. -/
theorem law_of_partition {U J : Type} [DecidableEq J] (V : Table U) (n : U→Bool) (part : U→J)
    (closed : ∀ a r,r≠3 ∨ n a=true → part (V.next a r)=part a)
    (each : ∀ j,MaterialLaw V (slice part n j)) : MaterialLaw V n := by
  constructor
  intro S inst T s v m f pk sym seed a routes
  let part' := part ∘ f.read
  let mask := fun j (b : S)=>slice part n j (f.read b)
  have stable (b : S) (r : I4) (ok : r≠3 ∨ m b=true) : part' (T.next b r)=part' b := by
    change part (f.read (T.next b r))=part (f.read b)
    rw [f.steps b r ok];exact closed _ _ (ok.imp_right fun h=>(f.bits b).symm.trans h)
  have le (j : J) (b : S) (h : mask j b=true) : m b=true :=
    (f.bits b).trans (slice_le part n j (f.read b) h)
  refine assemble_sections pk sym part' mask ?_ ?_ ?_ a routes
  · intro b;simpa [mask,part',slice] using f.bits b
  · exact stable
  · intro j
    have pull : InternalMap T V (mask j) (slice part n j) :=
      ⟨f.read,f.tags,fun _=>rfl,fun b r h=>f.steps b r (h.imp_right (le j b))⟩
    have sub (b : S) : mask j b=(if part' b=j then m b else false) := by
      simp only [mask,slice,part',Function.comp_apply,f.bits]
    refine (each j).certify pull pk ?_ ?_ a routes
    · intro b;rw [sub,sub,sym b]
      cases e : m b with
      | false => simp
      | true => rw [stable b 3 (Or.inr e)]
    · exact fun z hz=>seed z (fun b hb=>le j b (hz b hb))

theorem MaterialLaw.pull {U Z : Type} {V : Table U} {W : Table Z} {n b}
    (law : MaterialLaw W b) (g : InternalMap V W n b) : MaterialLaw V n := by
  constructor
  intro S inst T s v m f
  exact law.certify (f.comp g)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.law_of_points
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.law_of_partition
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.MaterialLaw.pull
