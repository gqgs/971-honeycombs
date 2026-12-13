import SquareHexOrbitDevelopment
import EndpointContinuation

/-! A quotient flag is a state together with a physical placement accumulated along
a gallery from the root. Quotient loops may change that placement. -/
namespace SquareHex.Lift
open Set Census.Geometry Census.PieceGluing SquareHex.Development
noncomputable section
variable {S G R : Type*} [Group G]

structure Record (S G R : Type*) [Group G] where
  root : S
  next : S → R → S
  step : S → R → G
  back : ∀ s r, next (next s r) r=s
  cancel : ∀ s r, step s r * step (next s r) r=1

namespace Record
variable (A : Record S G R)

/-- State-first presentation of the released rank-first continuation system. -/
def system : Census.EndpointContinuation.System S R G where
  next r s := A.next s r
  shift r s := A.step s r
  reverseState r s := A.back s r
  reverseFrame r s := A.cancel s r

abbrev advance (x : S × G) (r : R) := A.system.step r x
abbrev Path := A.system.Walk
abbrev base : S × G := (A.root,1)
abbrev returns := A.system.returns A.root
abbrev Label := A.system.Lift A.root
abbrev rootLabel : A.Label := A.system.base A.root
abbrev cross (x : A.Label) (r : R) := A.system.rank A.root r x
def adj (x y : A.Label) := ∃ r, A.cross x r=y
abbrev permutation (h : A.returns) := A.system.reindex A.root h
abbrev act (h : A.returns) (x : A.Label) := A.permutation h x

theorem twice (x : S × G) (r : R) : A.advance (A.advance x r) r=x :=
  A.system.step_back r x

theorem same_state (x y : A.Label) :
    x.val.1=y.val.1 ↔ ∃! h : A.returns, A.act h x=y :=
  ⟨A.system.same_state A.root,fun ⟨h,e,_⟩ => (A.system.same_state_iff A.root x y).mpr ⟨h,e⟩⟩

private theorem equiv_cross (h : A.returns) (x : A.Label) (r : R) :
    A.cross (A.act h x) r = A.act h (A.cross x r) :=
  (A.system.reindex_rank A.root h r x).symm

private theorem equiv_side (h : A.returns) (x y : A.Label) :
    A.adj x y ↔ A.adj (A.act h x) (A.act h y) := by
  constructor
  · rintro ⟨r,rfl⟩; exact ⟨r,A.equiv_cross ..⟩
  · rintro ⟨r,e⟩
    exact ⟨r,(A.permutation h).injective ((A.equiv_cross h x r).symm.trans e)⟩

theorem mark_transport {M : Type*} (mark : S → M) (h : A.returns) (x : A.Label) :
    mark (A.act h x).val.1=mark x.val.1 := rfl

theorem finite_adj [Finite R] : finiteNeighbors A.adj := by
  intro x
  apply (Set.finite_range (A.cross x)).subset
  intro y edge
  rcases edge with ⟨r,e⟩|⟨r,e⟩
  · exact ⟨r,e⟩
  · exact ⟨r,by rw [←e]; exact Subtype.ext (A.twice y.val r)⟩

private theorem labels_joined (x y : A.Label) : Relation.ReflTransGen A.adj x y := by
  have rev : Symmetric A.adj := by
    rintro i j ⟨r,e⟩
    exact ⟨r,by rw [←e]; exact A.system.rank_back A.root r i⟩
  exact (Relation.ReflTransGen.symmetric rev (A.system.reached_by_ranks A.root x)).trans
    (A.system.reached_by_ranks A.root y)

variable (P : SquareHex.Orbit.Representation G) (Q : S → Set Point)
def placed (x : A.Label) : Set Point := (P.motion x.val.2).toEquiv '' Q x.val.1

private def relabel (h : A.returns) : Relabel (A.placed P Q) A.adj where
  labels := A.permutation h
  motion := P.motion h.val
  seam := A.equiv_side h
  dom := by
    intro x p
    constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨z,hz,P.product ..⟩
    · rintro ⟨z,hz,e⟩
      exact ⟨z,hz,(P.motion h.val).toEquiv.injective ((P.product ..).symm.trans e)⟩

/-- Only attained quotient states need a representative. The representatives
can be selected by arbitrary paths; no consistency of these paths is needed. -/
abbrev State := Set.range (fun x : A.Label => x.val.1)
def rep (s : A.State) : A.Label := Classical.choose s.property
private theorem rep_state (s : A.State) : (A.rep s).val.1=s.val := Classical.choose_spec s.property

/-- Global development of the reachable placed flags. Requires ordinary
representative chamber data, nonempty physical side contacts and finite local
stars on the representatives. Global connectivity, return transitivity on each
state fiber, discreteness and global single-sheetedness are not inputs. -/
def develop_flags [Finite S] [Finite R] (o : Q A.root)
    (compact : ∀ s, IsCompact (Q s)) (conn : ∀ s, IsPreconnected (Q s))
    (seams : ∀ s r, (Q s ∩ (P.motion (A.step s r)).toEquiv '' Q (A.next s r)).Nonempty)
    (stars : ∀ s p, p∈A.placed P Q (A.rep s) →
      Nonempty (Star (A.placed P Q) A.adj (A.rep s) p)) :
    Space (A.placed P Q) A.adj ≃ₜ Point := by
  let D := A.placed P Q
  let sr : A.State := ⟨A.root,A.rootLabel,rfl⟩
  have qr : o.val∈Q (A.rep sr).val.1 := by rw [A.rep_state]; exact o.property
  have moves (x : A.Label) : ∃ s, ∃ h : A.returns, A.act h (A.rep s)=x := by
    let s : A.State := ⟨x.val.1,x,rfl⟩
    obtain ⟨h,e,_⟩ := (A.same_state (A.rep s) x).mp (A.rep_state s)
    exact ⟨s,h,e⟩
  apply global_finite_orbits D A.adj A.rep sr ⟨_,o.val,qr,rfl⟩
    (fun s => (compact _).image (P.motion _).continuous)
    (fun x => ((compact _).image (P.motion _).continuous).isClosed)
    (fun x => (conn _).image _ (P.motion _).continuous.continuousOn)
    A.finite_adj
  · intro x p hp
    obtain ⟨s,h,rfl⟩ := moves x
    let f := A.relabel P Q h
    let z := (P.motion h.val).toEquiv.symm p
    have hz : z ∈ D (A.rep s) := (f.dom _ _).mpr (by change (P.motion h.val).toEquiv ((P.motion h.val).toEquiv.symm p) ∈ D (A.act h (A.rep s)); simpa using hp)
    obtain ⟨t⟩ := stars s z hz
    have tt := SquareHex.Orbit.move_star D A.adj f t
    change Star _ _ (A.act h (A.rep s)) ((P.motion h.val).toEquiv z) at tt
    simpa [z] using Nonempty.intro tt
  · intro x y
    induction A.labels_joined x y with
    | refl => exact .refl
    | @tail b c path e ih =>
      obtain ⟨r,rfl⟩ := e
      apply ih.tail
      refine ⟨⟨r,rfl⟩,?_⟩
      obtain ⟨z,hz,w,hw,eq⟩ := seams b.val.1 r
      exact ⟨_,⟨z,hz,rfl⟩,w,hw,(P.product ..).trans (congrArg _ eq)⟩
  · intro x
    obtain ⟨s,h,e⟩ := moves x
    exact ⟨s,A.relabel P Q h,e⟩

@[simp] theorem developed_coordinate [Finite S] [Finite R] (o : Q A.root)
    (compact : ∀ s, IsCompact (Q s)) (conn : ∀ s, IsPreconnected (Q s))
    (seams : ∀ s r, (Q s ∩ (P.motion (A.step s r)).toEquiv '' Q (A.next s r)).Nonempty)
    (stars : ∀ s p, p∈A.placed P Q (A.rep s) → Nonempty (Star (A.placed P Q) A.adj (A.rep s) p))
    (x : Space (A.placed P Q) A.adj) :
    A.develop_flags P Q o compact conn seams stars x=develop (A.placed P Q) A.adj x := rfl


/-- Paths in the residue of a rank-d corner. They may contain genuine
closed returns and are evaluated on lifted labels. -/
def residue (d : R) := Relation.ReflTransGen (fun x y : A.Label => ∃ r, r≠d ∧ A.cross x r=y)

private theorem corner_const (d : R) (v : A.Label → Point)
    (stay : ∀ x r, r≠d → v (A.cross x r)=v x) {x y} (path : A.residue d x y) :
    v y=v x := by
  induction path with
  | refl => rfl
  | tail _ step ih => obtain ⟨r,ne,rfl⟩ := step; exact (stay _ _ ne).trans ih

/-- Once the developing map is injective, every chamber meeting the
chosen corner occurs in its rank-deleted residue. The only extra tests are
incidence in the chamber, matching on the retained ranks and exclusion
from the opposite neighbor. No stabilizer or ambient orbit is assumed. -/
theorem incident_iff_residue (d : R) (v : A.Label → Point)
    (inside : ∀ x, v x∈A.placed P Q x)
    (stay : ∀ x r, r≠d → v (A.cross x r)=v x)
    (away : ∀ x, v x∉A.placed P Q (A.cross x d))
    (inj : Function.Injective (develop (A.placed P Q) A.adj)) (x y : A.Label) :
    v x∈A.placed P Q y ↔ A.residue d x y := by
  constructor
  · intro hy
    let pred (a : Piece (A.placed P Q)) := a.2.val=v a.1 ∧ A.residue d x a.1
    have along {a b : Piece (A.placed P Q)} (eq : a.2.val=b.2.val)
        (edge : A.adj a.1 b.1) (yes : pred a) : pred b := by
      obtain ⟨r,move⟩ := edge
      have diff : r≠d := by
        rintro rfl
        apply away a.1
        rw [move,←yes.1,eq]
        exact b.2.property
      have vb := stay a.1 r diff
      rw [move] at vb
      exact ⟨eq.symm.trans (yes.1.trans vb.symm),yes.2.tail ⟨r,diff,move⟩⟩
    let observe : Space (A.placed P Q) A.adj → Prop := Quot.lift pred (by
      intro a b h
      obtain ⟨eq,edge⟩ := h
      apply propext
      refine ⟨along eq edge,along eq.symm ?_⟩
      obtain ⟨r,move⟩ := edge
      exact ⟨r,by rw [←move]; exact Subtype.ext (A.twice a.1.val r)⟩)
    have same := inj (a₁:=includeAt _ A.adj x (v x) (inside x)) (a₂:=includeAt _ A.adj y (v x) hy) rfl
    have atRoot : observe (includeAt _ A.adj x (v x) (inside x)) := ⟨rfl,.refl⟩
    exact (same ▸ atRoot : observe (includeAt _ A.adj y (v x) hy)).2
  · intro path
    rw [←A.corner_const d v stay path]
    exact inside y

/-- The point stabilizer *within the return group* is read off at a single
physical corner. This does not identify the return group with all unmarked
ambient symmetries. -/
theorem fixes_iff_residue (d : R) (v : A.Label → Point)
    (inside : ∀ x, v x∈A.placed P Q x)
    (stay : ∀ x r, r≠d → v (A.cross x r)=v x)
    (away : ∀ x, v x∉A.placed P Q (A.cross x d))
    (equiv : ∀ (h : A.returns) x, v (A.act h x)=(P.motion h.val).toEquiv (v x))
    (inj : Function.Injective (develop (A.placed P Q) A.adj)) (h : A.returns) (x : A.Label) :
    (P.motion h.val).toEquiv (v x)=v x ↔ A.residue d x (A.act h x) := by
  constructor
  · intro eq
    apply (A.incident_iff_residue P Q d v inside stay away inj x _).mp
    rw [←eq,←equiv]
    exact inside _
  · intro path
    exact (equiv h x).symm.trans (A.corner_const d v stay path)

end Record
end
end SquareHex.Lift
#print axioms SquareHex.Lift.Record.same_state
#print axioms SquareHex.Lift.Record.finite_adj
#print axioms SquareHex.Lift.Record.develop_flags
#print axioms SquareHex.Lift.Record.developed_coordinate
#print axioms SquareHex.Lift.Record.incident_iff_residue
#print axioms SquareHex.Lift.Record.fixes_iff_residue
