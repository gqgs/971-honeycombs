import MixedRankContinuation

/-! Equality of owners is a geometric predicate on the unions of closed
chambers. Interior points distinguish labels, including for infinite unions.
A retained supporting plane prevents a bypass through other erased facets. -/
namespace SquareHex.MixedMoves.Marked
open Set Census Census.Geometry Census.Geometry.Orientation KleinFans Template
open FreeInventory.Variable.Polygon SquareHex.NativeSites
noncomputable section

variable {S : Type*} {b : Bool} {V : Table S} {s : S} {ok : Valid b V}
local notation "D" => SquareHex.Lift.Record.placed (registered b V s ok) representation (chambers b V)

def stepAllowed (m : S→Bool) (x y : (registered b V s ok).Label) : Prop :=
  ∃ r,(registered b V s ok).cross x r=y ∧ (r≠3 ∨ m x.val.1=true)
def cluster (m : S→Bool) := Relation.ReflTransGen (stepAllowed (b:=b) (V:=V) (s:=s) (ok:=ok) m)
def erasedSymmetric (m : S→Bool) := ∀ a,m (V.next a 3)=m a
def atomicBody (x : (registered b V s ok).Label) : Set Point := {p | ∃ y,(registered b V s ok).residue 3 x y ∧ p∈D y}
def groupedBody (m : S→Bool) (x : (registered b V s ok).Label) : Set Point := {p | ∃ y,cluster m x y ∧ p∈D y}
def commonBody (m : S→Bool) (x y : (registered b V s ok).Label) : Prop :=
  ∃ z : (registered b V s ok).Label,atomicBody x⊆groupedBody m z ∧ atomicBody y⊆groupedBody m z

private theorem backward {m : S→Bool} (sym : erasedSymmetric (V:=V) m) :
    Symmetric (stepAllowed (b:=b) (V:=V) (s:=s) (ok:=ok) m) := by
  rintro x _ ⟨r,rfl,h⟩
  refine ⟨r,Subtype.ext ((registered b V s ok).twice x.val r),?_⟩
  rcases h with ne|on
  · exact Or.inl ne
  · by_cases eq : r=3
    · subst r; exact Or.inr ((sym x.val.1).trans on)
    · exact Or.inl eq

private theorem internal (m : S→Bool) {x y : (registered b V s ok).Label} (h : (registered b V s ok).residue 3 x y) : cluster m x y := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨r,ne,eq⟩ := e
    exact ih.tail ⟨r,eq,Or.inl ne⟩

theorem atom_subset_group [Finite S] (packets : ∀ a r,Nonempty (Packet b V a r))
    (m : S→Bool) (x z : (registered b V s ok).Label) : atomicBody x⊆groupedBody m z ↔ cluster m z x := by
  constructor
  · intro sub
    obtain ⟨p,inside,unique⟩ := private_point packets x
    obtain ⟨y,joined,hy⟩ := sub (show p∈atomicBody x from ⟨x,.refl,inside⟩)
    exact unique y hy ▸ joined
  · rintro joined p ⟨y,keep,inside⟩
    exact ⟨y,joined.trans (internal m keep),inside⟩

theorem common_iff_cluster [Finite S] (packets : ∀ a r,Nonempty (Packet b V a r))
    (m : S→Bool) (sym : erasedSymmetric (V:=V) m) (x y : (registered b V s ok).Label) :
    commonBody m x y ↔ cluster m x y := by
  constructor
  · rintro ⟨z,h,k⟩
    exact (Relation.ReflTransGen.symmetric (backward sym) ((atom_subset_group packets m x z).mp h)).trans
      ((atom_subset_group packets m y z).mp k)
  · intro h
    exact ⟨x,(atom_subset_group packets m x x).mpr .refl,(atom_subset_group packets m y x).mpr h⟩

/-- The retained source plane is an actual measured Lorentz facet. The
certificate places the component on its closed inward side. This condition
can be discharged by testing finitely many vertex signs for a finite group. -/
def supportedCuts (m : S→Bool) := ∀ x : (registered b V s ok).Label,m x.val.1=false →
  ∀ p∈groupedBody m x,0≤(atLabel x).form 3 (sectionMap (flat p))

theorem kept_separates (m : S→Bool) (support : supportedCuts (b:=b) (s:=s) (ok:=ok) m)
    (x : (registered b V s ok).Label) (off : m x.val.1=false) : ¬cluster m x ((registered b V s ok).cross x 3) := by
  intro path
  let y := (registered b V s ok).cross x 3
  have contains : corner 3 y∈groupedBody m x := ⟨y,path,corner_inside 3 y⟩
  have nonneg := support x off _ contains
  rw [corner_flat,Tetra.at_normalize ((atLabel y).time 3).ne',map_smul] at nonneg
  exact (not_lt_of_ge nonneg) (mul_neg_of_pos_of_neg (inv_pos.mpr ((atLabel y).time 3)) (contact x 3).other)

/-- Under the actual supporting-side test the bit is exactly physical
common ownership of the two closed atomic bodies, in both directions. -/
theorem bit_iff_common [Finite S] (packets : ∀ a r,Nonempty (Packet b V a r))
    (m : S→Bool) (sym : erasedSymmetric (V:=V) m)
    (support : supportedCuts (b:=b) (s:=s) (ok:=ok) m) (x : (registered b V s ok).Label) :
    m x.val.1=true ↔ commonBody m x ((registered b V s ok).cross x 3) := by
  rw [common_iff_cluster packets m sym]
  constructor
  · intro on; exact Relation.ReflTransGen.single ⟨3,rfl,Or.inr on⟩
  · intro path; cases h : m x.val.1 with
    | false => exact False.elim (kept_separates m support x h path)
    | true => rfl

end
end SquareHex.MixedMoves.Marked
#print axioms SquareHex.MixedMoves.Marked.atom_subset_group
#print axioms SquareHex.MixedMoves.Marked.common_iff_cluster
#print axioms SquareHex.MixedMoves.Marked.kept_separates
#print axioms SquareHex.MixedMoves.Marked.bit_iff_common
