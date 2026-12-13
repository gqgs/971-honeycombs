import MixedUnmarkedContinuation

/-! The full ambient symmetry stabilizer of a physical corner, including
motions outside the register's specified return action, is in bijection with
a short-mark filter on a single finite physical packet. -/
namespace SquareHex.MixedMoves.Marked
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal FreeInventory.Variable.Polygon
noncomputable section

variable {S : Type*} {b : Bool} {V : Table S} {s : S} {ok : Valid b V}

def bodyStabilizer (B : Set (Set Point)) (p : Point) :=
  {g : GroupOfMotions // (fun A : Set Point=>g.val '' A) '' B=B ∧ g.val p=p}

private theorem chart_state {x : FlagLabel V s ok} {r : I4} (Q : Packet b V x.val.1 r) (t : Fin Q.size) :
    ((Q.chart s ok x rfl).label t).val.1=Q.image t := by
  cases Q with
  | mk size width atlas bank checked separated image law back held start atState => subst r; rfl

private theorem corner_const {x y : FlagLabel V s ok} (r : I4) (path : (registered b V s ok).residue r x y) :
    KleinFans.corner r y=KleinFans.corner r x := by
  induction path with
  | refl => rfl
  | tail _ step ih => obtain ⟨j,ne,rfl⟩ := step; exact (corner_stay r _ j ne).trans ih

private def filter_fiber [Fintype S] (B : Set (Set Point)) (packets : ∀ a j,Nonempty (Packet b V a j))
    (m : S→Bool) (x : FlagLabel V s ok) (r : I4) (Q : Packet b V x.val.1 r)
    (criterion : ∀ g : Motion,(fun A : Set Point=>g.toEquiv '' A) '' B=B ↔
      ∃ y : FlagLabel V s ok,g.toEquiv=(representation.motion (rootMotion x y)).toEquiv ∧
      ∃ ps,shortChecks V V m m x.val.1 y.val.1 ps) :
    bodyStabilizer B (KleinFans.corner r x) ≃
      {t : Fin Q.size // ∃ pairs,shortChecks V V m m x.val.1 (Q.image t) pairs} := by
  let C := Q.chart s ok x rfl
  let Good := fun t : Fin Q.size=>∃ pairs,shortChecks V V m m x.val.1 (Q.image t) pairs
  have cert (t : {t // Good t}) : ∃ pairs,shortChecks V V m m x.val.1 (C.label t.val).val.1 pairs := by
    rw [chart_state]; exact t.property
  have ranked (t : {t // Good t}) (j : I4) :
      (rootMotion x (C.label t.val)).val (KleinFans.corner j x)=KleinFans.corner j (C.label t.val) := by
    obtain ⟨p,hp⟩ := cert t
    obtain ⟨F,hit,_⟩ := realize_short packets packets m m x (C.label t.val) hp
    have c := F.corners x j
    rw [hit] at c; exact c
  let f (t : {t // Good t}) : bodyStabilizer B (KleinFans.corner r x) := by
    refine ⟨rootMotion x (C.label t.val),?_,(ranked t r).trans (corner_const r ((C.exact_residue _).mpr ⟨_,rfl⟩))⟩
    exact (criterion _).mpr
      ⟨C.label t.val,rfl,cert t⟩
  apply Equiv.symm (Equiv.ofBijective f ?_)
  constructor
  · intro t u eq
    apply Subtype.ext
    apply C.injective
    apply corners_injective packets
    intro j
    have val := congrArg (fun k : bodyStabilizer B (KleinFans.corner r x)=>k.val.val (KleinFans.corner j x)) eq
    exact (ranked t j).symm.trans (val.trans (ranked u j))
  · intro g
    obtain ⟨y,eq,ps,certY⟩ := (criterion (representation.motion g.val)).mp g.property.1
    obtain ⟨F,atRoot,_⟩ := realize_short packets packets m m x y certY
    have moved := F.corners x r
    rw [atRoot,←eq] at moved
    have same := moved.symm.trans g.property.2
    let A := registered b V s ok
    have contained := corner_inside r y
    rw [same] at contained
    have path := (A.incident_iff_residue representation (chambers b V) r (KleinFans.corner r) (corner_inside r)
      (corner_stay r) (corner_away r) (physical_injective packets) x y).mp contained
    obtain ⟨t,hit⟩ := (C.exact_residue _).mp path
    have pass : Good t := by
      unfold Good; rw [←chart_state Q t,show (Q.chart s ok x rfl).label t=y from hit]
      exact ⟨ps,certY⟩
    refine ⟨⟨t,pass⟩,Subtype.ext (Subtype.ext ?_)⟩
    change (rootMotion x (C.label t)).val=g.val.val
    rw [hit]; exact eq.symm

def full_stabilizer_fiber {I : Type*} [Fintype S] (P : I→PresentedGroup)
    (packets : ∀ a j,Nonempty (Packet b V a j)) (m : S→Bool) (rep : Represents P V s ok m)
    (sym : erasedSymmetric (V:=V) m) (support : supportedCuts (b:=b) (s:=s) (ok:=ok) m)
    (x : FlagLabel V s ok) (r : I4) (Q : Packet b V x.val.1 r) :
    bodyStabilizer (bodies P) (KleinFans.corner r x) ≃
      {t : Fin Q.size // ∃ pairs,shortChecks V V m m x.val.1 (Q.image t) pairs} :=
  filter_fiber _ packets m x r Q (native_motion_iff P P packets packets m m rep rep sym sym support support x)

def atomic_stabilizer_fiber [Fintype S] (packets : ∀ a j,Nonempty (Packet b V a j))
    (x : FlagLabel V s ok) (r : I4) (Q : Packet b V x.val.1 r) :
    bodyStabilizer (modelFamily V s ok) (KleinFans.corner r x) ≃
      {t : Fin Q.size // ∃ pairs,shortChecks V V (fun _=>false) (fun _=>false) x.val.1 (Q.image t) pairs} :=
  filter_fiber _ packets _ x r Q (atomic_motion_iff packets packets x)

end
end SquareHex.MixedMoves.Marked
#print axioms SquareHex.MixedMoves.Marked.full_stabilizer_fiber
#print axioms SquareHex.MixedMoves.Marked.atomic_stabilizer_fiber
