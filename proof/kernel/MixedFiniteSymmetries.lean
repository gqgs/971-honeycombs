import MixedBodyFlags
import NativeUnmarkedGroups

/-! Unrooted ambient equivalence for physically presented mixed registers.
The finite relation can start at any reachable target state. A successful
relation produces the actual ambient motion, including its placement. -/
namespace SquareHex.MixedMoves.Marked
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation FreeInventory.Variable.Polygon SquareHex.NativeSites KleinFans Template Internal
noncomputable section

variable {S U : Type*} {b : Bool} {V : Table S} {Y : Table U} {s : S} {u : U}
    {ok : Valid b V} {oy : Valid b Y}

theorem FlagMotion.groups {g : Motion} (F : FlagMotion g V Y s u ok oy)
    (m : S→Bool) (n : U→Bool) (colors : ∀ x,m x.val.1=n (F.labels x).val.1) :
    (fun D : Set Point=>g.toEquiv '' D) '' groupFamily V s ok m=groupFamily Y u oy n := by
  have moves (x) : g.toEquiv '' groupedBody m x=groupedBody n (F.labels x) := by
    apply image_union g.toEquiv F.labels _ _ _ _ _ F.dom
    intro z; apply path_iff
    intro a c
    constructor
    · rintro ⟨r,rfl,h⟩
      exact ⟨r,(F.crosses a r).symm,h.imp id (fun t=>(colors a) ▸ t)⟩
    · rintro ⟨r,eq,h⟩
      exact ⟨r,F.labels.injective ((F.crosses a r).trans eq),h.imp id (fun t=>(colors a).symm ▸ t)⟩
  ext D
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨F.labels x,(moves x).symm⟩
  · rintro ⟨y,rfl⟩; obtain ⟨x,rfl⟩ := F.labels.surjective y
    exact ⟨_,mem_range_self x,moves x⟩

/-- Unbased finite certificate obtained directly from the induced map
on physical flags. Every pair in this finite relation is realized. -/
theorem FlagMotion.short [Fintype S] [Fintype U] {g : Motion} (F : FlagMotion g V Y s u ok oy)
    (m : S→Bool) (n : U→Bool) (colors : ∀ x,m x.val.1=n (F.labels x).val.1) (x : FlagLabel V s ok) :
    ∃ pairs,shortChecks V Y m n x.val.1 (F.labels x).val.1 pairs := by
  classical
  let pair := fun a : FlagLabel V s ok=>(a.val.1,(F.labels a).val.1)
  let ps := (range pair).toFinite.toFinset
  have mem (z : S×U) : z∈ps ↔ ∃ a,pair a=z := Set.Finite.mem_toFinset _
  refine ⟨ps,(mem _).mpr ⟨x,rfl⟩,?_⟩
  intro z hz
  obtain ⟨a,rfl⟩ := (mem _).mp hz
  refine ⟨Prod.ext (F.tags a) (colors a),fun r=>(mem _).mpr ⟨(registered b V s ok).cross a r,?_⟩⟩
  dsimp only [pair]; rw [F.crosses]; rfl

private theorem joined (x z : FlagLabel V s ok) :
    Relation.ReflTransGen (registered b V s ok).adj x z := by
  let A := registered b V s ok
  have sym : Symmetric A.adj := by rintro a _ ⟨r,rfl⟩; exact ⟨r,Subtype.ext (A.twice a.val r)⟩
  exact (Relation.ReflTransGen.symmetric sym (A.system.reached_by_ranks s x)).trans (A.system.reached_by_ranks s z)

def rootMotion (x : FlagLabel V s ok) (y : FlagLabel Y u oy) : GroupOfMotions := y.val.2*x.val.2⁻¹

/-- The short relation itself constructs the isometry from the two
root placements. Its proof applies to reachable states with stabilizers. -/
theorem realize_short [Finite S] [Finite U] (pv : ∀ a r,Nonempty (Packet b V a r))
    (py : ∀ a r,Nonempty (Packet b Y a r)) (m : S→Bool) (n : U→Bool)
    (x : FlagLabel V s ok) (y : FlagLabel Y u oy) {ps} (cert : shortChecks V Y m n x.val.1 y.val.1 ps) :
    ∃ F : FlagMotion (representation.motion (rootMotion x y)) V Y s u ok oy,
      F.labels x=y ∧ ∀ a,m a.val.1=n (F.labels a).val.1 := by
  let k := rootMotion x y
  let g := representation.motion k
  let R (a : FlagLabel V s ok) (c : FlagLabel Y u oy) := (a.val.1,c.val.1)∈ps ∧ k*a.val.2=c.val.2
  have start : R x y := ⟨cert.1,by simp [k,rootMotion]⟩
  have step {a c} (rel : R a c) (r) :
      R ((registered b V s ok).cross a r) ((registered b Y u oy).cross c r) := by
    have cl := cert.2 _ rel.1
    have next := cl.2 r
    have tau := congrArg Prod.fst cl.1
    have dest := congrArg Prod.fst (cert.2 _ next).1
    have same : code b V a.val.1 r=code b Y c.val.1 r := by
      change V.tag a.val.1=Y.tag c.val.1 at tau
      change V.tag (V.next a.val.1 r)=Y.tag (Y.next c.val.1 r) at dest
      simp [code,tau,dest]
    refine ⟨next,?_⟩
    change k*(a.val.2*element b (code b V a.val.1 r))=c.val.2*element b (code b Y c.val.1 r)
    rw [←mul_assoc,rel.2,same]
  have left (a : FlagLabel V s ok) : ∃ c,R a c := by
    induction joined x a with
    | refl => exact ⟨y,start⟩
    | tail _ e ih => obtain ⟨r,rfl⟩ := e; obtain ⟨c,h⟩ := ih; exact ⟨_,step h r⟩
  have right (c : FlagLabel Y u oy) : ∃ a,R a c := by
    induction joined y c with
    | refl => exact ⟨x,start⟩
    | tail _ e ih => obtain ⟨r,rfl⟩ := e; obtain ⟨a,h⟩ := ih; exact ⟨_,step h r⟩
  have sameCorner {a c} (h : R a c) : cornerMatch g a c := by
    have tag : V.tag a.val.1=Y.tag c.val.1 := congrArg Prod.fst (cert.2 _ h.1).1
    intro j
    change (representation.motion (k*a.val.2)).toEquiv (sourcePoint b (V.tag a.val.1) j)=_
    rw [h.2,tag]; rfl
  let f := fun a=>(left a).choose
  have rel a : R a (f a) := (left a).choose_spec
  have inj : Function.Injective f := by
    intro a c eq
    exact corners_injective pv a c (fun j=>g.toEquiv.injective ((sameCorner (rel a) j).trans (eq ▸ (sameCorner (rel c) j).symm)))
  have surj : Function.Surjective f := by
    intro c; obtain ⟨a,h⟩ := right c
    exact ⟨a,match_unique py g (sameCorner (rel a)) (sameCorner h)⟩
  let F : FlagMotion g V Y s u ok oy :=
    ⟨Equiv.ofBijective f ⟨inj,surj⟩,fun a=>congrArg Prod.fst (cert.2 _ (rel a).1).1,
      fun a=>sameCorner (rel a),fun a r=>forced_cross py g r (sameCorner (rel a)) (sameCorner (rel _))⟩
  exact ⟨F,match_unique py g (sameCorner (rel x)) (sameCorner start),
    fun a=>congrArg Prod.snd (cert.2 _ (rel a).1).1⟩

def nativeAtoms {I : Type*} (P : I→PresentedGroup) := {A : Set Point | ∃ i,A∈(P i).pieces}

theorem atoms_of_native {I J : Type*} (P : I→PresentedGroup) (Q : J→PresentedGroup) (g : Motion)
    (h : (fun X : Set Point=>g.toEquiv '' X) '' bodies P=bodies Q) :
    (fun X : Set Point=>g.toEquiv '' X) '' nativeAtoms P=nativeAtoms Q := by
  have f := (unmarked_family_iff P Q g).mp h
  ext X
  constructor
  · rintro ⟨Z,⟨i,hi⟩,rfl⟩
    have hmem := mem_image_of_mem (fun A : Set (Set Point)=>(fun B : Set Point=>g.toEquiv '' B) '' A)
      (show (P i).pieces∈piecesByOwner P from mem_range_self i)
    rw [f] at hmem
    obtain ⟨j,eq⟩ := hmem
    refine ⟨j,?_⟩
    change (Q j).pieces=(fun B : Set Point=>g.toEquiv '' B) '' (P i).pieces at eq
    rw [eq]; exact mem_image_of_mem _ hi
  · rintro ⟨j,hj⟩
    have hm : (Q j).pieces∈piecesByOwner Q := mem_range_self j
    rw [←f] at hm
    obtain ⟨_,⟨i,rfl⟩,eq⟩ := hm
    rw [←eq] at hj
    obtain ⟨Z,hZ,id⟩ := hj
    exact ⟨Z,⟨i,hZ⟩,id⟩

/-- Two unordered geometric equalities tie a finite register to a given
measured native presentation. They constrain no map between presentations,
no ranks, no flag labels, no bit equivalences and no stabilizers. -/
structure Represents {I : Type*} (P : I→PresentedGroup) (V : Table S) (s : S)
    (ok : Valid b V) (m : S→Bool) : Prop where
  atomic : modelFamily V s ok=nativeAtoms P
  native : groupFamily V s ok m=bodies P

theorem native_flag_motion {I J : Type*} [Finite S] [Finite U]
    (P : I→PresentedGroup) (Q : J→PresentedGroup)
    (pv : ∀ a r,Nonempty (Packet b V a r)) (py : ∀ a r,Nonempty (Packet b Y a r))
    (m : S→Bool) (n : U→Bool) (p : Represents P V s ok m) (q : Represents Q Y u oy n)
    (sm : erasedSymmetric (V:=V) m) (sn : erasedSymmetric (V:=Y) n)
    (cm : supportedCuts (b:=b) (s:=s) (ok:=ok) m) (cn : supportedCuts (b:=b) (s:=u) (ok:=oy) n)
    (g : Motion) (native : (fun X : Set Point=>g.toEquiv '' X) '' bodies P=bodies Q) :
    ∃ F : FlagMotion g V Y s u ok oy,∀ a,m a.val.1=n (F.labels a).val.1 := by
  have models := atoms_of_native P Q g native
  rw [←p.atomic,←q.atomic] at models
  let F := recoverCloud g pv py (cloud_of_bodies g models)
  refine ⟨F,fun a=>?_⟩
  rw [←p.native,←q.native] at native
  have c := F.common m n native a ((registered b V s ok).cross a 3)
  rw [F.crosses] at c
  have h := (bit_iff_common pv m sm cm a).trans (c.trans (bit_iff_common py n sn cn (F.labels a)).symm)
  cases h1 : m a.val.1 <;> cases h2 : n (F.labels a).val.1 <;> simp_all

/-- All ambient isometries, both orientations, at any source and target
root. Neither a root match nor a global flag map is an input. -/
theorem native_equivalence_iff {I J : Type*} [Fintype S] [Fintype U]
    (P : I→PresentedGroup) (Q : J→PresentedGroup)
    (pv : ∀ a r,Nonempty (Packet b V a r)) (py : ∀ a r,Nonempty (Packet b Y a r))
    (m : S→Bool) (n : U→Bool) (p : Represents P V s ok m) (q : Represents Q Y u oy n)
    (sm : erasedSymmetric (V:=V) m) (sn : erasedSymmetric (V:=Y) n)
    (cm : supportedCuts (b:=b) (s:=s) (ok:=ok) m) (cn : supportedCuts (b:=b) (s:=u) (ok:=oy) n)
    (x : FlagLabel V s ok) :
    (∃ g : Motion,(fun X : Set Point=>g.toEquiv '' X) '' bodies P=bodies Q) ↔
      ∃ y : FlagLabel Y u oy,∃ pairs,shortChecks V Y m n x.val.1 y.val.1 pairs := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨F,colors⟩ := native_flag_motion P Q pv py m n p q sm sn cm cn g h
    exact ⟨F.labels x,F.short m n colors x⟩
  · rintro ⟨y,ps,h⟩
    obtain ⟨F,_,colors⟩ := realize_short pv py m n x y h
    refine ⟨representation.motion (rootMotion x y),?_⟩
    rw [←p.native,←q.native]
    exact F.groups m n colors

theorem pins_placement {g : Motion} (F : FlagMotion g V Y s u ok oy) (x : FlagLabel V s ok) :
    g.toEquiv=(representation.motion (rootMotion x (F.labels x))).toEquiv := by
  let a : GroupOfMotions := ⟨g.toEquiv,g.metric⟩
  let y := F.labels x
  let t := V.tag x.val.1
  have span : Submodule.span ℝ (range (fun i=>FreeInventory.Variable.Polygon.unitLift (sourcePoint b t i)))=⊤ := by
    rw [←top_le_iff,←ray_spans b t]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨k,_,h⟩ := source_scale b t i
    exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  have eq : motionLift (representation.motion (a*x.val.2))=motionLift (representation.motion y.val.2) := by
    apply LinearMap.ext_on_range span
    intro i
    rw [motion_lift,motion_lift]
    have same := F.corners x i
    change g.toEquiv ((representation.motion x.val.2).toEquiv (sourcePoint b t i))=
      (representation.motion y.val.2).toEquiv (sourcePoint b (Y.tag y.val.1) i) at same
    rw [←F.tags x] at same
    exact congrArg FreeInventory.Variable.Polygon.unitLift same
  have mul : a*x.val.2=y.val.2 := by
    apply Subtype.ext; apply Equiv.ext
    intro p; apply inject_lift
    exact (motion_lift (representation.motion (a*x.val.2)) _).symm.trans ((DFunLike.congr_fun eq _).trans (motion_lift (representation.motion y.val.2) _))
  have unique : a=rootMotion x y := by rw [rootMotion,←mul,mul_inv_cancel_right]
  exact congrArg (fun k=>(representation.motion k).toEquiv) unique

/-- Identifies membership of a specified ambient isometry in the full
unmarked equivalence set. Self-equivalence gives the full symmetry group. -/
theorem native_motion_iff {I J : Type*} [Fintype S] [Fintype U]
    (P : I→PresentedGroup) (Q : J→PresentedGroup)
    (pv : ∀ a r,Nonempty (Packet b V a r)) (py : ∀ a r,Nonempty (Packet b Y a r))
    (m : S→Bool) (n : U→Bool) (p : Represents P V s ok m) (q : Represents Q Y u oy n)
    (sm : erasedSymmetric (V:=V) m) (sn : erasedSymmetric (V:=Y) n)
    (cm : supportedCuts (b:=b) (s:=s) (ok:=ok) m) (cn : supportedCuts (b:=b) (s:=u) (ok:=oy) n)
    (x : FlagLabel V s ok) (g : Motion) :
    (fun X : Set Point=>g.toEquiv '' X) '' bodies P=bodies Q ↔
      ∃ y : FlagLabel Y u oy,g.toEquiv=(representation.motion (rootMotion x y)).toEquiv ∧
        ∃ ps,shortChecks V Y m n x.val.1 y.val.1 ps := by
  constructor
  · intro native
    obtain ⟨F,cols⟩ := native_flag_motion P Q pv py m n p q sm sn cm cn g native
    exact ⟨F.labels x,pins_placement F x,F.short m n cols x⟩
  · rintro ⟨y,eq,ps,h⟩
    obtain ⟨F,_,cols⟩ := realize_short pv py m n x y h
    rw [eq,←p.native,←q.native]
    exact F.groups m n cols

end
end SquareHex.MixedMoves.Marked
#print axioms SquareHex.MixedMoves.Marked.realize_short
#print axioms SquareHex.MixedMoves.Marked.native_flag_motion
#print axioms SquareHex.MixedMoves.Marked.native_equivalence_iff
#print axioms SquareHex.MixedMoves.Marked.native_motion_iff
