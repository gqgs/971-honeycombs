import MixedPhysicalPanels

/-! Finite transports for a rank-deleted coloured template. Every matrix is
in the measured site basis at the root, with one positive denominator. -/
namespace SquareHex.MixedMoves.Template
open Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon Set
noncomputable section

structure Atlas (I : Type*) where
  root : I
  omitted : I4
  tag : I → I4
  turn : I → I4 → I
  letter : I → I4 → Fin 22
  denominator : ℤ
  entry : I → Mat

variable {I : Type*}
def Atlas.kept (T : Atlas I) (i j : I) := ∃ r, r≠T.omitted ∧ T.turn i r=j
def origin (T : Atlas I) := ∀ i j, T.entry T.root j i=(if i=j then T.denominator else 0,0)
def typed (b : Bool) (T : Atlas I) := ∀ t r, r≠T.omitted →
    let m := reads b (T.letter t r)
    m.src=T.tag t ∧ m.rank=r ∧ m.dst=T.tag (T.turn t r)
def productAt (b : Bool) (T : Atlas I) (t : I) (r j i : I4) : Prop :=
    let m := reads b (T.letter t r)
    zdot b (fun k=>T.entry t k i) (m.cols j)=zscale m.den (T.entry (T.turn t r) j i)
instance (b : Bool) (T : Atlas I) (t : I) (r j i : I4) : Decidable (productAt b T t r j i) :=
  inferInstanceAs (Decidable (_=_))

structure Checked (b : Bool) (T : Atlas I) : Prop where
  positive : 0<T.denominator
  start : origin T
  labels : typed b T
  paths : ∀ t, Relation.ReflTransGen T.kept T.root t
  products : ∀ t r, r≠T.omitted → ∀ j i, productAt b T t r j i

def vector (b : Bool) (T : Atlas I) (t : I) (j : I4) :=
  combine (fun i=>zval b (T.entry t j i)/(T.denominator:ℝ)) (frame b (T.tag T.root))

def Fits (b : Bool) (T : Atlas I) (t : I) (g : GroupOfMotions) :=
  ∀ j,motionLift (representation.motion g) (frame b (T.tag t) j)=vector b T t j

theorem fits_unique {b : Bool} {T : Atlas I} {t : I} {g h : GroupOfMotions}
    (a : Fits b T t g) (z : Fits b T t h) : g=h := by
  apply Subtype.ext
  apply motion_ext b (T.tag t) (representation.motion g) (representation.motion h)
  intro j
  rw [←motion_lift,←motion_lift]
  exact (a j).trans (z j).symm

private theorem root_fit {b : Bool} {T : Atlas I} (H : Checked b T) : Fits b T T.root 1 := by
  intro j
  rw [frame,motion_lift]
  change frame b (T.tag T.root) j=vector b T T.root j
  have nz : (T.denominator:ℝ)≠0 := by exact_mod_cast H.positive.ne'
  have entry (i) := H.start i j
  simp [vector,combine,entry,zval,ite_div,ite_smul,nz]

private theorem sum_combine (c : I4→ℝ) (u : I4→I4→ℝ) (v : I4→R4) :
    combine c (fun j=>combine (u j) v)=combine (fun i=>∑ j,c j*u j i) v := by
  simp only [combine,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem next_fit {b : Bool} {T : Atlas I} (H : Checked b T) {t : I} {g : GroupOfMotions}
    (fit : Fits b T t g) (r : I4) (hr : r≠T.omitted) :
    Fits b T (T.turn t r) (g*element b (T.letter t r)) := by
  let e := T.letter t r
  let m := reads b e
  have ty := H.labels t r hr
  intro j
  simp only [frame,motion_lift]
  change unitLift ((representation.motion g).toEquiv ((motion b e).toEquiv (site b (T.tag (T.turn t r)) j)))=_
  rw [←ty.2.2,←motion_lift (representation.motion g),motion_columns]
  change motionLift (representation.motion g) (combine _ (frame b m.src))=_
  rw [ty.1]
  have mapped : motionLift (representation.motion g)
      (combine (fun k=>coeff b e k j) (frame b (T.tag t)))=
      combine (fun k=>coeff b e k j) (vector b T t) := by
    have atSite (k) := fit k
    simp only [combine,map_sum,map_smul,atSite]
  rw [mapped]
  change combine _ (fun k=>combine _ (frame b (T.tag T.root)))=combine _ _
  rw [sum_combine]
  congr 1; funext i
  have eq := congrArg (zval b) (H.products t r hr j i)
  change zval b (zdot b (fun k=>T.entry t k i) (m.cols j))=zval b (zscale m.den (T.entry (T.turn t r) j i)) at eq
  rw [zval_dot,zval_scale] at eq
  have d : (T.denominator:ℝ)≠0 := by exact_mod_cast H.positive.ne'
  have n : (m.den:ℝ)≠0 := by exact_mod_cast (tables_den.1 b e).ne'
  simp only [Fin.sum_univ_four] at eq
  change (∑ k,(zval b (m.cols j k)/m.den)*(zval b (T.entry t k i)/T.denominator))=_
  rw [Fin.sum_univ_four]
  field_simp [d,n]
  linear_combination eq

theorem exists_fit {b : Bool} {T : Atlas I} (H : Checked b T) (t : I) :
    ∃! g, Fits b T t g := by
  have existsAt (v) : Relation.ReflTransGen T.kept T.root v → ∃ g,Fits b T v g := by
    intro path
    induction path with
    | refl => exact ⟨1,root_fit H⟩
    | tail _ step ih =>
      obtain ⟨r,hr,rfl⟩ := step
      obtain ⟨g,hg⟩ := ih
      exact ⟨_,next_fit H hg r hr⟩
  obtain ⟨g,hg⟩ := existsAt _ (H.paths t)
  exact ⟨g,hg,fun _ h=>fits_unique h hg⟩

def placement {b : Bool} {T : Atlas I} (H : Checked b T) (t : I) : GroupOfMotions :=
  (exists_fit H t).choose
theorem placement_fits {b : Bool} {T : Atlas I} (H : Checked b T) (t : I) :
    Fits b T t (placement H t) := (exists_fit H t).choose_spec.1
theorem placement_root {b : Bool} {T : Atlas I} (H : Checked b T) :
    placement H T.root=1 := fits_unique (placement_fits H T.root) (root_fit H)
theorem placement_step {b : Bool} {T : Atlas I} (H : Checked b T) (t : I) (r : I4) (hr : r≠T.omitted) :
    placement H (T.turn t r)=placement H t*element b (T.letter t r) :=
  fits_unique (placement_fits H (T.turn t r)) (next_fit H (placement_fits H t) r hr)

def endpoint (T : Atlas I) (t : I) : List I4 → I
  | [] => t
  | r::rs => endpoint T (T.turn t r) rs
def transport (b : Bool) (T : Atlas I) (t : I) : List I4 → GroupOfMotions
  | [] => 1
  | r::rs => element b (T.letter t r)*transport b T (T.turn t r) rs

/-- Every retained-rank word has the tabulated physical endpoint. In
particular every closed template gallery has identity ambient holonomy. -/
theorem gallery {b : Bool} {T : Atlas I} (H : Checked b T) (t : I) (w : List I4)
    (ok : T.omitted∉w) : placement H t * transport b T t w=placement H (endpoint T t w) := by
  induction w generalizing t with
  | nil => simp [transport,endpoint]
  | cons r w ih =>
    have ne : r≠T.omitted := by intro eq; exact ok (by simp [eq])
    simp only [transport,endpoint,←mul_assoc,←placement_step H t r ne]
    exact ih _ (fun mem=>ok (List.mem_cons_of_mem r mem))

theorem closed_word {b : Bool} {T : Atlas I} (H : Checked b T) (t : I) (w : List I4)
    (ok : T.omitted∉w) (back : endpoint T t w=t) : transport b T t w=1 := by
  apply mul_left_cancel (a:=placement H t)
  rw [gallery H t w ok,back,mul_one]

/-- Breadth-first parent indices suffice for the retained-rank path proof. -/
theorem paths_of_parents {n : ℕ} (T : Atlas (Fin n)) (p : Fin n→Fin n) (color : Fin n→I4)
    (tree : ∀ t,t=T.root ∨ (p t).val<t.val ∧ color t≠T.omitted ∧ T.turn (p t) (color t)=t) :
    ∀ t,Relation.ReflTransGen T.kept T.root t := by
  intro t
  induction t using (measure (fun x : Fin n=>x.val)).wf.induction with
  | h t ih =>
    rcases tree t with rfl|⟨lt,ne,eq⟩
    · exact .refl
    · exact (ih _ lt).tail ⟨_,ne,eq⟩

end
end SquareHex.MixedMoves.Template
#print axioms SquareHex.MixedMoves.Template.exists_fit
#print axioms SquareHex.MixedMoves.Template.gallery
#print axioms SquareHex.MixedMoves.Template.closed_word
