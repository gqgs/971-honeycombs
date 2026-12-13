import MixedFanWalls

/-! Assembly of the physical rank-deleted fans. The quotient domain is the
actual reachable Klein chamber system, glued along its named contacts. -/
namespace SquareHex.MixedMoves.KleinFans
open Census Census.Projective Census.Geometry Census.Geometry.Orientation Census.PieceGluing
open FreeInventory.Variable.Polygon SquareHex.NativeSites Set Template SquareHex.Patch
open SquareHex.Lift.Record.Chart
noncomputable section
set_option maxHeartbeats 1600000

theorem compose_ray (g h : GroupOfMotions) (z : R4) :
    linearPlacement (g*h) z=linearPlacement g (linearPlacement h z) :=
  DFunLike.congr_fun (compose_lifts g h) z
theorem identity_rays (b : Bool) (t : I4) : (physicalTetra b t 1).ray=Panels.ray b t := by
  funext j
  exact DFunLike.congr_fun one_lift _

def chambers {S : Type*} (b : Bool) (V : Table S) (s : S) := baseBody b (V.tag s)
variable {S : Type*} {b : Bool} {V : Table S} {root : S} {ok : Valid b V}

def atLabel (x : (registered b V root ok).Label) := physicalTetra b (V.tag x.val.1) x.val.2

theorem placed_cut (s : S) (g : GroupOfMotions) :
    (representation.motion g).toEquiv '' chambers b V s=
      flat ⁻¹' cut (physicalTetra b (V.tag s) g).ray := by
  ext p
  obtain ⟨q,rfl⟩ := (representation.motion g).toEquiv.surjective p
  exact (representation.motion g).toEquiv.injective.mem_set_image.trans (moved_body g _ q).symm

theorem adjacent_tetra (s : S) (g : GroupOfMotions) (r : I4) (valid : Valid b V) :
    (physicalTetra b (V.tag s) g).Across
      (physicalTetra b (V.tag (V.next s r)) (g*element b (code b V s r))) r := by
  let e := code b V s r
  let m := reads b e
  have src : m.src=V.tag s := (valid s r).2.1
  have dst : m.dst=V.tag (V.next s r) := (valid s r).2.2.2.1
  have rank : m.rank=r := (valid s r).2.2.1
  constructor
  · intro j ne
    change linearPlacement (g*element b e) (Panels.ray b (V.tag (V.next s r)) j)=
      linearPlacement g (Panels.ray b (V.tag s) j)
    rw [compose_ray,←dst,←src]
    exact congrArg (linearPlacement g) (Panels.shared_rays b e j (rank.symm ▸ ne))
  · change Panels.wall b (V.tag s) r ((linearPlacement g).symm
      (linearPlacement (g*element b e) (Panels.ray b (V.tag (V.next s r)) r)))<0
    rw [compose_ray,LinearEquiv.symm_apply_apply,←dst,←src,←rank]
    exact Panels.opposite_ray b e

theorem contact (x : (registered b V root ok).Label) (r : I4) : (atLabel x).Across (atLabel ((registered b V root ok).cross x r)) r :=
  adjacent_tetra x.val.1 x.val.2 r ok

theorem domain_label (x : (registered b V root ok).Label) (z : Point) :
    z∈(registered b V root ok).placed representation (chambers b V) x ↔ flat z∈cut (atLabel x).ray := by
  change z∈((representation.motion x.val.2).toEquiv '' chambers b V x.val.1) ↔ _
  rw [placed_cut]; rfl

variable {I : Type*} {T : Atlas I} {k : ℕ} {B : Bank I k}
def actualFan (H : Checked b T) (sep : Separated b T B) {p : I→S} (hp : projection T V p)
    (back : ∀ t r,r≠T.omitted → T.turn (T.turn t r) r=t)
    (x : (registered b V root ok).Label) (a : I) (base : p a=x.val.1) :
    let C := projected H sep V root ok hp back x a base;
    Fan C ((registered b V root ok).placed representation (chambers b V)) (rows (fun t=>atLabel (C.label t))) := by
  let C := projected H sep V root ok hp back x a base
  let P := fun t=>atLabel (C.label t)
  change Fan C _ (rows P)
  exact {
    facet := facet P
    uses _ _ := Iff.rfl
    body t z := by rw [geometric_atom]; exact domain_label _ _
    full t := by rw [geometric_atom]; exact (P t).full
    disjoint t u h := by
      by_contra ne
      have eq (v : I) : (P v).ray=rebase (x.val.2*(placement H a)⁻¹) (developedRay H v) := by
        funext j
        change linearPlacement (x.val.2*((placement H a)⁻¹*placement H v)) (Panels.ray b (V.tag (p v)) j)=_
        rw [←hp.1 v,←mul_assoc,compose_ray]; rfl
      rw [geometric_atom,geometric_atom,eq t,eq u] at h
      exact h.ne_empty (Set.disjoint_iff_inter_eq_empty.mp (disjoint_cuts H sep _ ne))
    proper := proper P
    distinct := distinct P
    matchSide t r ne := by
      have adj : (P t).Across (P (C.next t r)) r := by
        change (atLabel (C.label t)).Across (atLabel (C.label (C.next t r))) _
        rw [C.label_step _ _ ne]; exact contact _ _
      obtain ⟨same,op⟩ := across_rows P t (C.next t r) r adj
      refine ⟨⟨r,same.symm⟩,op,?_⟩
      intro z h zero
      rw [geometric_atom] at h ⊢
      exact adj.panel h ((wall_zero P t r z).mp zero)
    rim t r ne z h u zero := by
      have adj : (P t).Across (P (C.next t r)) r := by
        change (atLabel (C.label t)).Across (atLabel (C.label (C.next t r))) _
        rw [C.label_step _ _ ne]; exact contact _ _
      rw [geometric_atom] at h u
      exact (wall_zero P t _ z).mpr (adj.rim h u _ ((wall_zero P _ _ z).mp zero))
    opposite t z ht hu := by
      exact (wall_zero P t _ _).mpr ((contact (C.label t) T.omitted).on_plane ((domain_label _ _).mp ht)
        ((domain_label _ _).mp hu)) }

theorem no_common (D : Tetra) (z : Triple) : ∃ r, D.form r (sectionMap z)≠0 := by
  by_contra! vanish
  obtain ⟨c,_,eq⟩ := (D.halfspaces _).mpr (fun r=>(vanish r).ge)
  have zero (j) : c j=0 := by
    have h := D.evaluate j c
    rw [eq,vanish] at h
    exact (mul_eq_zero.mp h.symm).resolve_right D.positive.ne'
  have ev := congrFun eq 3
  simp [combine,zero,sectionMap,hom,four] at ev

theorem packet_star {r : I4} (x : (registered b V root ok).Label) (Q : Packet b V x.val.1 r) (z : Point)
    (inside : z∈(registered b V root ok).placed representation (chambers b V) x) (off : (atLabel x).form r (sectionMap (flat z))≠0) :
    Nonempty (SquareHex.Development.Star ((registered b V root ok).placed representation (chambers b V)) (registered b V root ok).adj x z) := by
  let C₀ := projected Q.checked Q.separated V root ok Q.preserves Q.back x Q.start Q.atState
  let P₀ := fun t=>atLabel (C₀.label t)
  let F := actualFan (root:=root) (ok:=ok) (H:=Q.checked) (sep:=Q.separated) (hp:=Q.preserves) (back:=Q.back) (x:=x) (a:=Q.start) (base:=Q.atState)
  have strict : (rows P₀).wall (facet P₀ C₀.start Q.atlas.omitted) (flat z)≠0 := by
    apply (wall_zero P₀ C₀.start Q.atlas.omitted (flat z)).not.mpr
    change (atLabel (C₀.label C₀.start)).form Q.atlas.omitted _≠0
    rw [C₀.label_start,Q.held]; exact off
  exact ⟨star_at F inside strict⟩

theorem base_contact (s : S) (r : I4) (valid : Valid b V) :
    (chambers b V s ∩ (representation.motion (element b (code b V s r))).toEquiv '' chambers b V (V.next s r)).Nonempty := by
  let e := element b (code b V s r)
  let P := physicalTetra b (V.tag s) 1
  let Q := physicalTetra b (V.tag (V.next s r)) e
  have adj : P.Across Q r := by simpa only [one_mul] using adjacent_tetra s 1 r valid
  let j : I4 := if r=0 then 1 else 0
  have ne : j≠r := by unfold j; split <;> grind
  obtain ⟨z,eq⟩ := P.normal_point j
  refine ⟨z,?_,?_⟩
  · change flat z∈cut (Panels.ray b (V.tag s))
    rw [eq,←identity_rays]
    exact P.vertex_mem j
  · rw [placed_cut]; change flat z∈cut Q.ray
    rw [eq,←adj.share j ne]; exact Q.vertex_mem j

/-- Whole-space development now requires only a checked finite local packet
at every state and rank. All local coverage, compactness, nonfolding and
seam conditions are derived for the physical mixed chambers. -/
def whole_space [Finite S] (b : Bool) (V : Table S) (root : S) (ok : Valid b V)
    (packets : ∀ s r,Nonempty (Packet b V s r)) :
    Space ((registered b V root ok).placed representation (chambers b V)) (registered b V root ok).adj ≃ₜ Point := by
  let R := registered b V root ok
  let D (s) := physicalTetra b (V.tag s) 1
  have body (s) : chambers b V s=flat ⁻¹' cut (D s).ray := by rw [show (D s).ray=_ from identity_rays b _]; rfl
  let z := ((D root).normal_point 0).choose
  have eq := ((D root).normal_point 0).choose_spec
  have mem : z∈chambers b V root := by rw [body]; change flat z∈cut (D root).ray; rw [show flat z=_ from eq]; exact (D root).vertex_mem _
  apply R.develop_flags representation (chambers b V) ⟨z,mem⟩
    (fun s=>body s ▸ (D s).compact_body) (fun s=>body s ▸ (D s).connected_body) (fun s r=>base_contact s r ok)
  intro s p inside
  let x := R.rep s
  obtain ⟨r,off⟩ := no_common (atLabel x) (flat p)
  obtain ⟨q⟩ := packets x.val.1 r
  exact packet_star x q p inside off

theorem actual_develop [Finite S] (b : Bool) (V : Table S) (root : S) (ok : Valid b V)
    (packets : ∀ s r,Nonempty (Packet b V s r))
    (z : Space ((registered b V root ok).placed representation (chambers b V)) (registered b V root ok).adj) :
    whole_space b V root ok packets z=
      develop ((registered b V root ok).placed representation (chambers b V)) (registered b V root ok).adj z := rfl

end
end SquareHex.MixedMoves.KleinFans
#print axioms SquareHex.MixedMoves.KleinFans.actualFan
#print axioms SquareHex.MixedMoves.KleinFans.whole_space
#print axioms SquareHex.MixedMoves.KleinFans.actual_develop
