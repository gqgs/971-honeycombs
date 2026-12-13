import SquareHexLiftedFlags
import SquareHexPolyhedralResidues

/-! From finite local projector and frame equations to the actual lifted
residue. Quotient states need not distinguish distinct physical flags. -/
namespace SquareHex.Lift.Record
open Set Census.Geometry Census.PieceGluing
noncomputable section
variable {S G R T : Type*} [Group G] (A : SquareHex.Lift.Record S G R) (d : R)

/-- Successor and frame multiplication are required only for the retained
ranks. The local chart can have many flags projecting to the same state. -/
structure Chart (T : Type*) (x : A.Label) where
  start : T
  next : T → R → T
  proj : T → S
  frame : T → G
  rootState : proj start=x.val.1
  rootFrame : frame start=1
  connected : ∀ t, Relation.ReflTransGen (fun i j => ∃ r, r≠d ∧ next i r=j) start t
  states : ∀ t r, r≠d → proj (next t r)=A.next (proj t) r
  products : ∀ t r, r≠d → frame (next t r)=frame t*A.step (proj t) r
  distinguish : Function.Injective (fun t => (proj t,frame t))

variable {A d} {x : A.Label} (C : Chart A d T x)
namespace Chart

def raw (t : T) : S × G := (C.proj t,x.val.2*C.frame t)

private theorem raw_start : C.raw C.start=x.val :=
  Prod.ext C.rootState (by simp [raw,C.rootFrame])

private theorem step_raw (t r) (h : r≠d) : C.raw (C.next t r)=A.advance (C.raw t) r :=
  Prod.ext (C.states t r h) (by change x.val.2*C.frame (C.next t r)=(x.val.2*C.frame t)*A.step (C.proj t) r; rw [C.products t r h,mul_assoc])

private theorem reaches (t : T) : A.Path A.base (C.raw t) := by
  induction C.connected t with
  | refl => rw [C.raw_start]; exact x.property
  | tail _ st ih => obtain ⟨r,hr,rfl⟩ := st; exact ih.tail ⟨r,(C.step_raw _ _ hr).symm⟩

def label (t : T) : A.Label := ⟨C.raw t,C.reaches t⟩

theorem label_start : C.label C.start=x := Subtype.ext C.raw_start
theorem label_step (t r) (h : r≠d) : C.label (C.next t r)=A.cross (C.label t) r :=
  Subtype.ext (C.step_raw t r h)

theorem injective : Function.Injective C.label := by
  intro t u eq
  apply C.distinguish
  exact Prod.ext (congrArg (fun z : A.Label => z.val.1) eq)
    (mul_left_cancel (congrArg (fun z : A.Label => z.val.2) eq))

/-- The table contains *all and only* the reachable lifted flags of the
rank-deleted residue, even if a quotient rank is a nonidentity self-loop. -/
theorem exact_residue (y : A.Label) : A.residue d x y ↔ ∃ t, C.label t=y := by
  constructor
  · intro p
    induction p with
    | refl => exact ⟨C.start,C.label_start⟩
    | tail _ e ih =>
      obtain ⟨t,rfl⟩ := ih
      obtain ⟨r,ne,rfl⟩ := e
      exact ⟨C.next t r,C.label_step t r ne⟩
  · rintro ⟨t,rfl⟩
    induction C.connected t with
    | refl => rw [C.label_start]; exact .refl
    | tail _ e ih =>
      obtain ⟨r,ne,rfl⟩ := e
      exact ih.tail ⟨r,ne,(C.label_step _ _ ne).symm⟩

/-- The return group acts simply transitively on each fiber of the state
map. Restricting to this finite chart gives an exact bijection; no
multiplicity of a marking is assumed. -/
def returnFiber : {h : A.returns // A.residue d x (A.act h x)} ≃ {t : T // C.proj t=x.val.1} := by
  let f (t : {t : T // C.proj t=x.val.1}) : {h : A.returns // A.residue d x (A.act h x)} := by
    have eq : x.val.1=(C.label t.val).val.1 := t.property.symm
    let h := ((A.same_state x _).mp eq).choose
    have act : A.act h x=C.label t.val := ((A.same_state x _).mp eq).choose_spec.1
    exact ⟨h,act ▸ (C.exact_residue (C.label t.val)).mpr ⟨t.val,rfl⟩⟩
  have acts (t) : A.act (f t).val x=C.label t.val :=
    ((A.same_state x _).mp t.property.symm).choose_spec.1
  apply Equiv.symm
  apply Equiv.ofBijective f
  constructor
  · intro t u he
    apply Subtype.ext
    apply C.injective
    rw [←acts t,←acts u,he]
  · rintro ⟨h,hr⟩
    obtain ⟨t,eq⟩ := (C.exact_residue _).mp hr
    have st := congrArg (fun z : A.Label => z.val.1) eq
    let u : {t : T // C.proj t=x.val.1} := ⟨t,st⟩
    refine ⟨u,Subtype.ext ?_⟩
    have same := (acts u).trans eq
    exact Subtype.ext (mul_right_cancel (congrArg (fun z : A.Label => z.val.2) same))

variable (P : SquareHex.Orbit.Representation G) (Q : S → Set Point) (v : A.Label → Point)

def physicalStabilizer (inside : ∀ z, v z∈A.placed P Q z)
    (stay : ∀ z r, r≠d → v (A.cross z r)=v z)
    (away : ∀ z, v z∉A.placed P Q (A.cross z d))
    (equiv : ∀ (h : A.returns) z, v (A.act h z)=(P.motion h.val).toEquiv (v z))
    (inj : Function.Injective (develop (A.placed P Q) A.adj)) :
    {h : A.returns // (P.motion h.val).toEquiv (v x)=v x} ≃ {t : T // C.proj t=x.val.1} :=
  (Equiv.subtypeEquivRight (fun h => A.fixes_iff_residue P Q d v inside stay away equiv inj h x)).trans C.returnFiber

/-- If the chart at one vertex hits every attained state, the return motions
are transitive on the actual distinguished corners of the placed flags. -/
theorem vertex_transitive
    (stay : ∀ z r, r≠d → v (A.cross z r)=v z)
    (equiv : ∀ (h : A.returns) z, v (A.act h z)=(P.motion h.val).toEquiv (v z))
    (projects : ∀ y : A.Label, ∃ t, C.proj t=y.val.1) (y : A.Label) :
    ∃ h : A.returns, (P.motion h.val).toEquiv (v x)=v y := by
  obtain ⟨t,eq⟩ := projects y
  obtain ⟨h,move,_⟩ := (A.same_state (C.label t) y).mp eq
  have same (t : T) : v (C.label t)=v x := by
    induction C.connected t with
    | refl => rw [C.label_start]
    | tail _ edge ih =>
      obtain ⟨r,ne,rfl⟩ := edge
      rw [C.label_step _ _ ne,stay _ _ ne,ih]
  exact ⟨h,by rw [←same t,←equiv,move]⟩

end Chart

/-- Rank-invariant state markings descend to physical registered corners
and are automatically invariant under the return motions. In particular
rank two indexes physical polygon centers in a barycentric flag system. -/
theorem physical_marks {M : Type*} (x₀ : M) (P : SquareHex.Orbit.Representation G)
    (Q : S → Set Point) (v : A.Label → Point)
    (inside : ∀ x, v x∈A.placed P Q x)
    (stay : ∀ x r, r≠d → v (A.cross x r)=v x) (away : ∀ x, v x∉A.placed P Q (A.cross x d))
    (inj : Function.Injective (develop (A.placed P Q) A.adj))
    (mark : S → M) (fixed : ∀ s r, r≠d → mark (A.next s r)=mark s) :
    ∃ color : Point → M, ∀ x : A.Label, color (v x)=mark x.val.1 := by
  classical
  have unique (x y : A.Label) (eq : v x=v y) : mark y.val.1=mark x.val.1 := by
    have path := (A.incident_iff_residue P Q d v inside stay away inj x y).mp (eq.symm ▸ inside y)
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨r,ne,rfl⟩ := step
      exact (fixed _ r ne).trans (ih (eq.trans (stay _ r ne)))
  let color (p : Point) := if h : ∃ x, v x=p then mark (Classical.choose h).val.1 else x₀
  refine ⟨color,?_⟩
  intro x
  have h : ∃ y, v y=v x := ⟨x,rfl⟩
  simpa only [color,dif_pos h] using unique x (Classical.choose h) (Classical.choose_spec h).symm

end
end SquareHex.Lift.Record
#print axioms SquareHex.Lift.Record.Chart.exact_residue
#print axioms SquareHex.Lift.Record.Chart.returnFiber
#print axioms SquareHex.Lift.Record.Chart.physicalStabilizer
#print axioms SquareHex.Lift.Record.Chart.vertex_transitive
#print axioms SquareHex.Lift.Record.physical_marks

/-! Extending a finite chart around a vertex to flags through any point with
positive barycentric weight at that vertex. Reachability, even at a lower
dimensional face, is computed with the actual seams through the point. -/
namespace SquareHex.Lift.Record.Chart
open Set Census.Geometry SquareHex.Patch SquareHex.Development Census.PieceGluing
noncomputable section
variable {S G R T W : Type*} [Group G] {A : SquareHex.Lift.Record S G R} {d : R} {x : A.Label}
variable (C : Chart A d T x) (D : A.Label → Set Point) (rows : Data T W Triple)

/-- Per-corner finite geometric tests. Every retained side has a whole
facet match. Its codimension-two rim on the omitted facet agrees on the
two incident chambers. This is a test of intersections of actual planes;
there are no windows, galleries or fixed radii in this input. -/
structure Fan where
  facet : T → R → W
  uses : ∀ t w, rows.uses t w ↔ ∃ r, facet t r=w
  body : ∀ t p, p∈D (C.label t) ↔ flat p∈atom rows t
  full : ∀ t, (interior (atom rows t)).Nonempty
  disjoint : ∀ t u, (interior (atom rows t) ∩ interior (atom rows u)).Nonempty → t=u
  proper : ∀ w, ∃ z, rows.wall w z≠0
  distinct : ∀ w k, w≠k → ∃ z, rows.wall w z=0 ∧ rows.wall k z≠0
  matchSide : ∀ t r, r≠d →
    rows.uses (C.next t r) (facet t r) ∧
    rows.side (C.next t r) (facet t r)≠rows.side t (facet t r) ∧
    ∀ z∈atom rows t, rows.wall (facet t r) z=0 → z∈atom rows (C.next t r)
  rim : ∀ t r, r≠d → ∀ z∈atom rows t, z∈atom rows (C.next t r) →
    rows.wall (facet (C.next t r) d) z=0 → rows.wall (facet t d) z=0
  opposite : ∀ t p, p∈D (C.label t) → p∈D (A.cross (C.label t) d) →
    rows.wall (facet t d) (flat p)=0

variable {C D rows} (F : Fan C D rows)

private def reachesAt (p : Point) (t : T) :=
  Relation.ReflTransGen (fun a b => ∃ r, r≠d ∧ C.next a r=b ∧ p∈D (C.label b)) C.start t

/-- Strictness of the omitted side propagates through exactly those panels
that contain the point. This rules out an unexamined exit from the chart. -/
private theorem active_mem {p : Point} (hp : p∈D x)
    (strict : rows.wall (F.facet C.start d) (flat p)≠0) {t : T} (atT : reachesAt (d:=d) (C:=C) (D:=D) p t) :
    p∈D (C.label t) ∧ rows.wall (F.facet t d) (flat p)≠0 := by
  induction atT with
  | refl => exact ⟨C.label_start.symm ▸ hp,strict⟩
  | tail _ edge ih =>
    obtain ⟨r,ne,rfl,mem⟩ := edge
    exact ⟨mem,fun on => ih.2 (F.rim _ _ ne _ ((F.body _ p).mp ih.1) ((F.body _ p).mp mem) on)⟩

/-- A representative point needs only one corner of positive barycentric
weight. The finite fan then supplies its complete physical star, including
simultaneous crossings. Pairwise interior separation, full facets and rim
matches replace all point-dependent gallery and coverage hypotheses. -/
def star_at [Finite T] [Finite W] {p : Point} (hp : p∈D x)
    (strict : rows.wall (F.facet C.start d) (flat p)≠0) : Star D A.adj x p := by
  classical
  let V := {t : T // reachesAt (d:=d) (C:=C) (D:=D) p t}
  let L (i : V) := C.label i.val
  let s := (Set.finite_range L).toFinset
  let source (i : V) : ↥s := ⟨L i, (Set.Finite.mem_toFinset _).mpr (mem_range_self i)⟩
  have onto : Function.Surjective source := by
    rintro ⟨y,hy⟩
    obtain ⟨t,ht⟩ := (Set.Finite.mem_toFinset _).mp hy
    exact ⟨t,Subtype.ext ht⟩
  let e := Equiv.ofBijective source ⟨fun i j eq=>Subtype.ext (C.injective (congrArg Subtype.val eq)),onto⟩
  have atLabel (j : ↥s) : C.label (e.symm j).val=j.val := congrArg Subtype.val (e.apply_symm_apply j)
  let data : Data V W Triple := ⟨rows.wall,fun i=>rows.uses i.val,fun i=>rows.side i.val⟩
  let root : V := ⟨C.start,.refl⟩
  apply SquareHex.Residue.star_of_geometry (rows:=data)
  refine {
    labels := s
    base := C.label_start ▸ (source root).property
    source := source
    owner := e.symm
    ordinary := e.symm_apply_apply
    window := univ
    opens := isOpen_univ
    here := trivial
    physical := ?_
    atCenter := ?_
    closedLabels := ?_
    copies := ?_
    full := fun a=>F.full a.val
    separated := fun a b h=>Subtype.ext (F.disjoint _ _ h)
    proper := F.proper
    distinct := F.distinct
    facets := ?_ }
  · intro j z _
    rw [←atLabel j]
    exact F.body _ _
  · intro j
    exact (F.body _ p).mp (active_mem F hp strict (e.symm j).property).1
  · intro j hj k edge hk
    let i := e.symm ⟨j,hj⟩
    have eq : C.label i.val=j := atLabel ⟨j,hj⟩
    obtain ⟨r,step⟩ : A.adj j k := by
      rcases edge with a|⟨r,rev⟩
      · exact a
      · exact ⟨r,by rw [←rev]; exact Subtype.ext (A.twice k.val r)⟩
    rw [←eq] at step
    have act := active_mem F hp strict i.property
    have ne : r≠d := by rintro rfl; exact act.2 (F.opposite _ p act.1 (step.symm ▸ hk))
    have dest := (C.label_step i.val r ne).trans step
    let u : V := ⟨C.next i.val r, i.property.tail ⟨r,ne,rfl,dest.symm ▸ hk⟩⟩
    exact dest ▸ (source u).property
  · intro j z _ _
    have eq : (source (e.symm j)).val=j.val := atLabel j
    rw [eq]
    exact ⟨.stay _,.stay _⟩
  · intro a w use
    obtain ⟨r,eq⟩ := (F.uses a.val w).mp use
    subst w
    have mem := active_mem F hp strict a.property
    have pa := (F.body _ p).mp mem.1
    by_cases on : rows.wall (F.facet a.val r) (flat p)=0
    · right
      have ne : r≠d := fun h=>mem.2 (h ▸ on)
      obtain ⟨used,opposite,shared⟩ := F.matchSide a.val r ne
      have pb := (F.body _ p).mpr (shared _ pa on)
      let dest : V := ⟨C.next a.val r,a.property.tail ⟨r,ne,rfl,pb⟩⟩
      exact ⟨dest,⟨r,(C.label_step a.val r ne).symm⟩,used,opposite,shared⟩
    · left
      apply lt_of_le_of_ne (pa _ use)
      intro h
      apply on
      cases side : rows.side a.val (F.facet a.val r) <;>
        simpa [data,sideValue,SquareHex.Zone.oriented,side] using h.symm

/-- Whole-space development from rank-deleted fan checks on the finitely
many state representatives. The last algebraic test says the four opposite
planes of one representative simplex have no common point. -/
def global_of_fans {S G R : Type*} [Group G] [Finite S] [Finite R]
    (B : SquareHex.Lift.Record S G R) (P : SquareHex.Orbit.Representation G) (Q : S→Set Point)
    (o : Q B.root) (compact : ∀ s, IsCompact (Q s)) (conn : ∀ s, IsPreconnected (Q s))
    (seams : ∀ s r, (Q s ∩ (P.motion (B.step s r)).toEquiv '' Q (B.next s r)).Nonempty)
    {U N : B.State→R→Type*} [∀ s r, Finite (U s r)] [∀ s r, Finite (N s r)]
    (chart : ∀ s r, Chart B r (U s r) (B.rep s))
    (rows : ∀ s r, Data (U s r) (N s r) Triple)
    (fans : ∀ s r, Fan (chart s r) (B.placed P Q) (rows s r))
    (independent : ∀ s, ¬∃ z : Triple, ∀ r,
      (rows s r).wall ((fans s r).facet (chart s r).start r) z=0) :
    Space (B.placed P Q) B.adj ≃ₜ Point :=
  B.develop_flags P Q o compact conn seams fun s p hp => by
    classical
    have ex : ∃ r, (rows s r).wall ((fans s r).facet (chart s r).start r) (flat p)≠0 := by
      by_contra! all
      exact independent s ⟨flat p,all⟩
    obtain ⟨r,ok⟩ := ex
    exact ⟨star_at (fans s r) hp ok⟩

end
end SquareHex.Lift.Record.Chart
/-- info: 'SquareHex.Lift.Record.Chart.star_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.Lift.Record.Chart.star_at
/-- info: 'SquareHex.Lift.Record.Chart.global_of_fans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.Lift.Record.Chart.global_of_fans
