import E01RegisteredRows
import MixedFacetOwnership

namespace SquareHex.E01Mass.Centered.Seams
open Set Census.Geometry SquareHex.MixedMoves SquareHex.MixedMoves.Marked Relation
noncomputable section

abbrev OldFlag (w : Fin 14) (s : Fin 44) := (registered true (rowTable w) s (row_valid w)).Label
abbrev Owner {w s} (x y : OldFlag w s) := cluster (ownerBit w) x y
abbrev oldPose {w s} (x : OldFlag w s) := representation.motion x.val.2

/-- Compare motions as maps on the entire Klein ball, relative to the chosen old flag. -/
def Tracks {w s} (x : OldFlag w s) (z : Position) (y : OldFlag w s) : Prop :=
  y.val.1=z.1 ∧ ∀ p,(oldPose y).toEquiv p=(oldPose x).toEquiv (z.2.toEquiv p)

private theorem tracks_start {w s} (x : OldFlag w s) : Tracks x (x.val.1,Motion.id) x :=
  ⟨rfl,fun _=>rfl⟩

private theorem tracks_cross {w s} {x y : OldFlag w s} {z t : Position} (h : Tracks x z y)
    (r : Fin 4) (st : t.1=next w z.1 r)
    (update : ∀ p,t.2.toEquiv p=z.2.toEquiv ((motion true (rowLetter w z.1 r)).toEquiv p)) :
    Tracks x t ((registered true (rowTable w) s (row_valid w)).cross y r) := by
  refine ⟨?_,?_⟩
  · change next w y.val.1 r=t.1
    rw [h.1,st]
  · intro p
    change (oldPose y).toEquiv ((motion true (MixedMoves.code true (rowTable w) y.val.1 r)).toEquiv p)=_
    rw [registered_letter,h.2,h.1,update]

private theorem tracks_unique_old {w s} {x y v : OldFlag w s} {z : Position}
    (h : Tracks x z y) (k : Tracks x z v) : y=v := by
  apply Subtype.ext
  apply Prod.ext (h.1.trans k.1.symm)
  apply Subtype.ext
  exact Equiv.ext (fun p=>(h.2 p).trans (k.2 p).symm)

theorem orbit_to_owner {w s} (x : OldFlag w s) (z : Flag w x.val.1) :
    ∃ y : OldFlag w s,Owner x y ∧ Tracks x z.val y := by
  obtain ⟨z,path⟩:=z
  induction path with
  | refl=>exact ⟨x,.refl,tracks_start x⟩
  | tail _ e ih=>
    obtain ⟨y,old,seen⟩:=ih
    obtain ⟨r,ok,st,mv⟩:=e
    refine ⟨_,old.tail ⟨r,rfl,?_⟩,tracks_cross seen r st mv⟩
    rw [seen.1]
    exact (registered_permits ..).mp ok

theorem owner_to_orbit {w s} {x y : OldFlag w s} (path : Owner x y) :
    ∃ z : Flag w x.val.1,Tracks x z.val y := by
  induction path with
  | refl=>exact ⟨start ..,tracks_start x⟩
  | tail _ e ih=>
    obtain ⟨z,seen⟩:=ih
    obtain ⟨r,rfl,ok⟩:=e
    rw [seen.1] at ok
    let t:=cross z r ((registered_permits ..).mpr ok)
    exact ⟨t,tracks_cross seen r rfl (fun _=>rfl)⟩

private theorem tracks_unique_new {w s} {x y : OldFlag w s} {z t : Flag w x.val.1}
    (h : Tracks x z.val y) (k : Tracks x t.val y) : z=t := by
  apply Subtype.ext
  apply Prod.ext (h.1.symm.trans k.1)
  have e : z.val.2.toEquiv=t.val.2.toEquiv :=
    Equiv.ext (fun p=>(oldPose x).toEquiv.injective ((h.2 p).symm.trans (k.2 p)))
  have extMotion {a b : Motion} (eq : a.toEquiv=b.toEquiv) : a=b := by cases a;cases b;congr
  exact extMotion e

/-- A literal bijection between retained placements and flags of the original
registered owner component, including every return motion at a repeated state. -/
def ownerEquiv {w s} (x : OldFlag w s) : Flag w x.val.1 ≃ {y : OldFlag w s // Owner x y} := by
  let f (z : Flag w x.val.1) : {y : OldFlag w s // Owner x y}:=
    ⟨(orbit_to_owner x z).choose,(orbit_to_owner x z).choose_spec.1⟩
  apply Equiv.ofBijective f
  constructor
  · intro z t eq
    have h:= (orbit_to_owner x z).choose_spec.2
    have k:= (orbit_to_owner x t).choose_spec.2
    have matchZ : Tracks x z.val (f z).val:=h
    have matchT : Tracks x t.val (f t).val:=k
    rw [eq] at matchZ
    exact tracks_unique_new matchZ matchT
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz⟩:=owner_to_orbit hy
    exact ⟨z,Subtype.ext (tracks_unique_old (orbit_to_owner x z).choose_spec.2 hz)⟩

theorem ownerEquiv_tracks {w s} (x : OldFlag w s) (z : Flag w x.val.1) :
    Tracks x z.val (ownerEquiv x z).val := (orbit_to_owner x z).choose_spec.2

end
end SquareHex.E01Mass.Centered.Seams
#print axioms SquareHex.E01Mass.Centered.Seams.orbit_to_owner
#print axioms SquareHex.E01Mass.Centered.Seams.owner_to_orbit
#print axioms SquareHex.E01Mass.Centered.Seams.ownerEquiv
#print axioms SquareHex.E01Mass.Centered.Seams.ownerEquiv_tracks
