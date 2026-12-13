import MixedFlagMotions
import SquareHexLocalProjectors
import KleinFlagObservations

/-! Actual Klein motions for a rank record carrying the mixed short tags.
Finite side indices are recovered from the source tag, rank and destination
tag. The two concrete quotient graphs are the first actions of the locked
metric-40 and metric-73 streams. -/
namespace SquareHex.MixedMoves
open Set Census Geometry Census.Geometry.Orientation FreeInventory.Variable.Polygon
noncomputable section

def ambientGroup : Subgroup (Equiv.Perm Point) where
  carrier := {f | ∀ x y, coshSq (f x) (f y)=coshSq x y}
  one_mem' := fun _ _=>rfl
  mul_mem' := fun {a b} ha hb x y => (ha (b x) (b y)).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    simpa using (ha (a.symm x) (a.symm y)).symm

abbrev GroupOfMotions := ↥ambientGroup
def representation : SquareHex.Orbit.Representation GroupOfMotions where
  motion g := ⟨g.val,g.property⟩
  identity _ := rfl
  product _ _ _ := rfl
def element (b : Bool) (e : Fin 22) : GroupOfMotions := ⟨(motion b e).toEquiv,(motion b e).metric⟩

structure Table (S : Type*) where
  tag : S→I4
  next : S→I4→S

variable {S : Type*}
def findCode (b : Bool) (a r c : I4) : Fin 22 :=
  ((List.finRange 22).find? fun i => let m := reads b i; m.src==a && m.rank==r && m.dst==c).getD 0
def code (b : Bool) (T : Table S) (s : S) (r : I4) := findCode b (T.tag s) r (T.tag (T.next s r))
abbrev Valid (b : Bool) (T : Table S) := ∀ s r,
  T.next (T.next s r) r=s ∧
  (reads b (code b T s r)).src=T.tag s ∧ (reads b (code b T s r)).rank=r ∧
  (reads b (code b T s r)).dst=T.tag (T.next s r) ∧ code b T (T.next s r) r=reverseMove (code b T s r)

def registered (b : Bool) (T : Table S) (root : S) (ok : Valid b T) :
    SquareHex.Lift.Record S GroupOfMotions I4 where
  root := root
  next := T.next
  step s r := element b (code b T s r)
  back s r := (ok s r).1
  cancel s r := by
    apply Subtype.ext
    apply Equiv.ext
    intro p
    change (motion b (code b T s r)).toEquiv ((motion b (code b T (T.next s r) r)).toEquiv p)=p
    rw [(ok s r).2.2.2.2]
    exact physical_cancel .. 

/-- A physical step on a lifted flag is represented by the matrix validated
for its two observed tags; this holds for every reachable placement. -/
theorem registered_steps (b : Bool) (T : Table S) (root : S) (ok : Valid b T)
    (x : (registered b T root ok).Label) (r j : I4) :
    let A := registered b T root ok
    let y := A.cross x r
    let e := code b T x.val.1 r
    unitLift (((representation.motion y.val.2).toEquiv) (site b (T.tag y.val.1) j))=
      SquareHex.NativeSites.motionLift (representation.motion x.val.2) (moved b e j) := by
  dsimp only
  let e := code b T x.val.1 r
  change unitLift ((representation.motion x.val.2).toEquiv ((motion b e).toEquiv
    (site b (T.tag (T.next x.val.1 r)) j)))=_
  rw [←(ok x.val.1 r).2.2.2.1,←SquareHex.NativeSites.motion_lift,motion_columns]

def observations {M : Type*} (b : Bool) (T : Table S) (root : S) (ok : Valid b T) (mark : S→M) :
    SquareHex.Flag.Data (registered b T root ok).Label (I4 × M) where
  frame x i := (representation.motion x.val.2).toEquiv (site b (T.tag x.val.1) i)
  tag x := (T.tag x.val.1,mark x.val.1)
  next r x := (registered b T root ok).cross x r

/-- The finite measured signature including all four cross-frame Grams
is computed from the short state color and its four neighboring tags. -/
def signatures {M : Type*} (b : Bool) (T : Table S) (mark : S→M) : SquareHex.Flag.Table S (I4×M) where
  step r s := T.next s r
  obs s := ((T.tag s,mark s),fun i j=>pairing (site b (T.tag s) i) (site b (T.tag s) j),
    fun r i j=>∑ k,coeff b (code b T s r) k i*pairing (site b (T.tag s) j) (site b (T.tag s) k))

theorem presents_short {M : Type*} (b : Bool) (T : Table S) (root : S) (ok : Valid b T) (mark : S→M) :
    SquareHex.Flag.presents (observations b T root ok mark) (signatures b T mark) (fun x=>x.val.1) := by
  refine ⟨?_,fun _ _=>rfl⟩
  intro x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · funext i j
    exact (pairing_motion (representation.motion x.val.2) _ _).symm
  · funext r i j
    let e := code b T x.val.1 r
    let g := representation.motion x.val.2
    change _=pairing (g.toEquiv ((motion b e).toEquiv (site b (T.tag (T.next x.val.1 r)) i)))
      (g.toEquiv (site b (T.tag x.val.1) j))
    rw [pairing_motion,pair_sym,←(ok x.val.1 r).2.2.2.1,←(ok x.val.1 r).2.1,cross_observation,(ok x.val.1 r).2.1]
    rfl


/-- The archive's finite relation uses just the two short face colors and
rank successors. It makes no tests of real number equality. -/
def shortChecks {U M : Type*} (T : Table S) (V : Table U) (m : S→M) (n : U→M)
    (s : S) (t : U) (pairs : Finset (S×U)) :=
  (s,t)∈pairs ∧ ∀ z∈pairs, (T.tag z.1,m z.1)=(V.tag z.2,n z.2) ∧
    ∀ r, (T.next z.1 r,V.next z.2 r)∈pairs

private theorem compare_signatures {U M : Type*} (b : Bool) (T : Table S) (V : Table U) (m : S→M) (n : U→M)
    (s : S) (t : U) (pairs : Finset (S×U)) :
    shortChecks T V m n s t pairs ↔ SquareHex.Flag.checks (signatures b T m) (signatures b V n) s t pairs := by
  constructor
  · rintro ⟨root,ok⟩
    refine ⟨root,fun z hz=>⟨?_,(ok z hz).2⟩⟩
    have same : T.tag z.1=V.tag z.2 := congrArg Prod.fst (ok z hz).1
    refine Prod.ext (ok z hz).1 (Prod.ext ?_ ?_)
    · simp [signatures,same]
    · funext r i j
      have localTag : T.tag (T.next z.1 r)=V.tag (V.next z.2 r) :=
        congrArg Prod.fst (ok _ ((ok z hz).2 r)).1
      simp [signatures,code,same,localTag]
  · rintro ⟨root,ok⟩
    exact ⟨root,fun z hz=>⟨congrArg Prod.fst (ok z hz).1,(ok z hz).2⟩⟩

private theorem placed_span {M : Type*} (b : Bool) (T : Table S) (s : S) (h : Valid b T) (m : S→M)
    (x : (registered b T s h).Label) :
    Submodule.span ℝ (range (fun i=>unitLift ((observations b T s h m).frame x i)))=⊤ := by
  let t := T.tag x.val.1
  let g := representation.motion x.val.2
  have rightInv : (SquareHex.NativeSites.motionLift g).comp (SquareHex.NativeSites.motionLift g.inv)=LinearMap.id := by
    apply LinearMap.ext_on_range (frame_spans b t)
    intro i; simp [frame,SquareHex.NativeSites.motion_lift,Motion.inv]
  have surj : Function.Surjective (SquareHex.NativeSites.motionLift g) :=
    fun v=>⟨_,DFunLike.congr_fun rightInv v⟩
  have eq := congrArg (Submodule.map (SquareHex.NativeSites.motionLift g)) (frame_spans b t)
  rw [Submodule.map_span,←Set.range_comp,Submodule.map_top,LinearMap.range_eq_top.mpr surj] at eq
  simpa only [Function.comp_def,frame,SquareHex.NativeSites.motion_lift] using eq

/-- No geometric hypotheses: for either mixed metric, a finite relation on
the actual short tags is equivalent to a unique ambient Klein motion matching
the four physical sites and marks after every rank word. A geometry-free
state quotient need not be the unmarked set of all native cells. -/
theorem short_ambient {U M : Type*} [Fintype S] [Fintype U] (b : Bool) (T : Table S) (V : Table U)
    (s : S) (t : U) (ht : Valid b T) (hv : Valid b V) (m : S→M) (n : U→M) :
    (∃ pairs,shortChecks T V m n s t pairs) ↔
    ∃! g : Motion, SquareHex.Flag.word_alignment g (observations b T s ht m) (observations b V t hv n)
      (registered b T s ht).rootLabel (registered b V t hv).rootLabel := by
  let D := observations b T s ht m
  let B := observations b V t hv n
  let x := (registered b T s ht).rootLabel
  let y := (registered b V t hv).rootLabel
  apply Iff.trans _ (SquareHex.Flag.word_congruence D B x y (placed_span b V t hv n))
  rw [SquareHex.Flag.language_iff_certificate D B (signatures b T m) (signatures b V n) _ _
    (presents_short ..) (presents_short ..)]
  exact exists_congr (compare_signatures b T V m n s t)

/- BEGIN ARCHIVE FIXTURES -/
def firstFour : Table (Fin 20) where
  tag := ![1,1,2,0,2,0,0,3,0,3,1,1,2,3,2,0,3,0,0,0]
  next := ![
    ![0,10,2,1],
    ![1,11,4,0],
    ![2,16,0,3],
    ![3,17,6,2],
    ![4,9,1,5],
    ![5,8,8,4],
    ![6,15,3,7],
    ![7,14,9,6],
    ![8,5,5,9],
    ![9,4,7,8],
    ![10,0,12,11],
    ![11,1,14,10],
    ![12,13,10,13],
    ![13,12,16,12],
    ![14,7,11,15],
    ![15,6,18,14],
    ![16,2,13,17],
    ![17,3,19,16],
    ![18,19,15,19],
    ![19,18,17,18]]

def firstFive : Table (Fin 22) where
  tag := ![0,0,0,3,3,0,2,1,1,2,0,2,1,1,2,0,0,3,0,3,0,0]
  next := ![
    ![0,0,0,1],
    ![1,1,2,0],
    ![2,5,1,3],
    ![3,6,4,2],
    ![4,11,3,4],
    ![5,2,5,6],
    ![6,3,7,5],
    ![7,12,6,8],
    ![8,13,9,7],
    ![9,17,8,10],
    ![10,18,10,9],
    ![11,4,12,11],
    ![12,7,11,13],
    ![13,8,14,12],
    ![14,19,13,15],
    ![15,20,16,14],
    ![16,16,15,16],
    ![17,9,19,18],
    ![18,10,21,17],
    ![19,14,17,20],
    ![20,15,20,19],
    ![21,21,18,21]]
/- END ARCHIVE FIXTURES -/

/-- All ranks of both literal graphs select valid inverse pairs of actual
ambient motions. The second record includes a rank-three quotient self-loop. -/
theorem first_valid : Valid false firstFour ∧ Valid true firstFive := by decide

/-- Every two-step return along the same side fixes each physical point in
both archived records, including their quotient self-loops. -/
theorem first_records :
    (∀ s r, (registered false firstFour 0 first_valid.1).step s r *
      (registered false firstFour 0 first_valid.1).step (firstFour.next s r) r=1) ∧
    (∀ s r, (registered true firstFive 0 first_valid.2).step s r *
      (registered true firstFive 0 first_valid.2).step (firstFive.next s r) r=1) :=
  ⟨(registered false firstFour 0 first_valid.1).cancel,(registered true firstFive 0 first_valid.2).cancel⟩

/-- The first 20-state return is both a fixed quotient state and an actual
motion carrying the centered prism corner to its distinct adjacent site. -/
theorem first_quotient_return :
    let A := registered false firstFour 0 first_valid.1
    A.next 0 0=0 ∧ (representation.motion (A.step 0 0)).toEquiv (site false 1 0)=site false 1 1 ∧
    site false 1 0 ≠ site false 1 1 := by
  refine ⟨by decide,?_,?_⟩
  · apply inject_lift
    have h := motion_columns false 6 0
    change unitLift ((motion false 6).toEquiv (site false 1 0))=frame false 1 1
    refine h.trans ?_
    simp [moved,combine,coeff,reads,shortMove,zval,Fin.sum_univ_four]
  · have h := measured_gram false 1 0 1
    have n : gnum false 1 0 1=(56,8) := by decide
    rw [n] at h
    intro eq
    change _=_*Projective.form (unitLift (site false 1 0)) (unitLift (site false 1 1)) at h
    rw [eq,lift_pair,pair_self] at h
    norm_num [zval,den,rad] at h
    linarith [Real.sqrt_nonneg 21]

end
end SquareHex.MixedMoves
#print axioms SquareHex.MixedMoves.registered_steps
/-- info: 'SquareHex.MixedMoves.presents_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.MixedMoves.presents_short
#print axioms SquareHex.MixedMoves.first_records
#print axioms SquareHex.MixedMoves.first_quotient_return
/-- info: 'SquareHex.MixedMoves.first_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SquareHex.MixedMoves.first_valid

/-- info: 'SquareHex.MixedMoves.short_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.MixedMoves.short_ambient
