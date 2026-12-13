import E01ArchivePhysicalSeams
namespace SquareHex.E01Mass.Centered.Seams
open Set Census.Geometry SquareHex.KleinNearest Relation
open private listed_back from E01ConnectedRecovery
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 16384
private def Reciprocal (w : Fin 14) (a : Fin 44) (r : Fin 4) := permits w a r →
   permits w (next w a r) r ∧ next w (next w a r) r=a ∧
     rowLetter w (next w a r) r=MixedMoves.reverseMove (rowLetter w a r)
private instance (w a r) : Decidable (Reciprocal w a r) := by unfold Reciprocal permits;infer_instance
private theorem reciprocal : ∀ w a r,Reciprocal w a r := by decide +kernel

abbrev Position := Fin 44 × Motion
def Step (w : Fin 14) (x y : Position) := ∃ r,permits w x.1 r ∧ y.1=next w x.1 r ∧
  ∀ p,y.2.toEquiv p=x.2.toEquiv ((MixedMoves.motion true (rowLetter w x.1 r)).toEquiv p)

private theorem reverse (w : Fin 14) : Symmetric (Step w) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ ⟨r,ok,e,h⟩
  change b=next w a r at e;subst b
  obtain ⟨allowed,twice,inv⟩:=reciprocal w a r ok
  refine ⟨r,allowed,twice.symm,?_⟩
  intro p
  change u.toEquiv p=v.toEquiv ((MixedMoves.motion true (rowLetter w (next w a r) r)).toEquiv p)
  rw [inv,h,MixedMoves.physical_cancel]

abbrev Flag (w : Fin 14) (a : Fin 44) := {x : Position // ReflTransGen (Step w) (a,Motion.id) x}
def start (w : Fin 14) (a : Fin 44) : Flag w a := ⟨(a,Motion.id),.refl⟩
def cross {w a} (x : Flag w a) (r : Fin 4) (ok : permits w x.val.1 r) : Flag w a :=
  ⟨(next w x.val.1 r,(MixedMoves.motion true (rowLetter w x.val.1 r)).then x.val.2),x.property.tail ⟨r,ok,rfl,fun _=>rfl⟩⟩
def Adj {w a} (x y : Flag w a) := Step w x.val y.val
theorem cross_exists {w a} (x : Flag w a) (r : Fin 4) (ok : permits w x.val.1 r) :
    Adj x (cross x r ok) := ⟨r,ok,rfl,fun _=>rfl⟩

private theorem paths {w a} (x y : Flag w a) : ReflTransGen Adj x y := by
  have fromBase (z : Position) (path : ReflTransGen (Step w) (a,Motion.id) z) :
      ReflTransGen Adj (start w a) ⟨z,path⟩ := by
    induction path with
    | refl=>exact .refl
    | tail _ e ih=>exact ih.tail e
  exact (ReflTransGen.symmetric (fun _ _ h=>reverse _ h) (fromBase x.val x.property)).trans (fromBase y.val y.property)

def atFlag {w a} (x : Flag w a) : MaterialChart := registeredChart w x.val.1 x.val.2
def reachedSites (w : Fin 14) (a : Fin 44) : Set Point := ⋃ x : Flag w a,(atFlag x).vertices
def reachedUnion (w : Fin 14) (a : Fin 44) : Set Point := ⋃ x : Flag w a,body (atFlag x).vertices
def reachedAtoms (w : Fin 14) (a : Fin 44) : Set (Set Point) := range (fun x : Flag w a=>body (atFlag x).vertices)

private theorem edge_back {w a} {x y : Flag w a} (h : Adj x y) : (atFlag x).back (atFlag y) := by
  obtain ⟨r,ok,e,update⟩:=h
  simpa only [atFlag,e] using registered_back w x.val.1 r ok x.val.2 y.val.2 update

/-- One finite material cloud bounds every vertex reached by any retained word,
including words which return to the same quotient state with a new motion. -/
theorem reached_bound {w a} (x : Flag w a) : reachedSites w a⊆(atFlag x).listed := by
  apply iUnion_subset;intro y
  have atSite : (atFlag y).vertices⊆(atFlag y).listed := image_mono (model_sub _)
  apply atSite.trans
  clear atSite
  have path:=paths x y
  induction path with
  | refl=>exact Subset.rfl
  | tail _ e ih=>exact (listed_back (edge_back e)).trans ih

/-- Every actual constituent in the original-motion orbit is intrinsically
recognized from its unmarked vertex hull, for every one of the 616 roots.
This implication has no convexity or gluing premise. -/
theorem reached_hull (w : Fin 14) (a : Fin 44) :
    (reachedSites w a).Finite ∧ corners (body (reachedSites w a))=reachedSites w a ∧
      reachedAtoms w a⊆recovered (body (reachedSites w a)) := by
  let S:=reachedSites w a
  let P (x : Flag w a):=(atFlag x).move.toEquiv.symm '' S
  have base (x : Flag w a) : proto (atFlag x).key⊆P x := by
    intro p hp;exact ⟨_,subset_iUnion _ x (mem_image_of_mem _ hp),Equiv.symm_apply_apply _ _⟩
  have cap (x : Flag w a) : P x⊆cloud (atFlag x).key := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨p,hp,rfl⟩:=reached_bound x hq
    simpa using hp
  have finite (x : Flag w a) : (P x).Finite :=
    ((Set.toFinite {i : Id | i∈material (atFlag x).key}).image _).subset (cap x)
  have push (x : Flag w a) : (atFlag x).move.toEquiv '' P x=S := Equiv.image_symm_image _ _
  let o:=start w a
  have fin : S.Finite := push o ▸ (finite o).image _
  refine ⟨fin,?_,?_⟩
  · change corners (body S)=S
    rw [←push o,←body_image _ (finite o),←corners_image,corners_subcloud (cap o)]
  · rintro _ ⟨x,rfl⟩
    have h:=moved_subcloud (base x) (cap x) (atFlag x).move
    rw [body_image _ (finite x),push x] at h
    have fp : (proto (atFlag x).key).Finite := (finite x).subset (base x)
    rwa [body_image _ fp] at h

/-- For the retained orbit itself the only additional input for *equality*
with the recovered subdivision is convexity of its placed union. -/
theorem recovered_retained (w : Fin 14) (a : Fin 44)
    (cv : Convex ℝ (flat '' reachedUnion w a)) :
    corners (reachedUnion w a)=reachedSites w a ∧ recovered (reachedUnion w a)=reachedAtoms w a := by
  exact (recovered_component (atFlag (w:=w) (a:=a)) (start w a) Adj paths (fun h=>edge_back h) cv).2

end
end SquareHex.E01Mass.Centered.Seams
#print axioms SquareHex.E01Mass.Centered.Seams.cross_exists
#print axioms SquareHex.E01Mass.Centered.Seams.reached_bound
#print axioms SquareHex.E01Mass.Centered.Seams.reached_hull
#print axioms SquareHex.E01Mass.Centered.Seams.recovered_retained
