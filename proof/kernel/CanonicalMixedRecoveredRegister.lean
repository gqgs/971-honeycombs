import CanonicalMixedPhysicalSeamRecognition

/-! The local physical premise concerns only the far side of a material
facet. The other three moves, both inverse laws, the quotient action and
its ownership mark are constructed, without a supplied finite record. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section

variable {I : Type*} {b : Bool} {P : I→MeasuredCell}

private theorem inverse_types : ∀ b e, let u:=reads b e; let v:=reads b (reverseMove e)
    v.src=u.dst ∧ v.rank=u.rank ∧ v.dst=u.src := by decide

private theorem lookup : ∀ b e,let u:=reads b e;findCode b u.src u.rank u.dst=e := by decide

private theorem inner_only : ∀ b e k,(reads b e).rank≠3 → (reads b e).src=(reads b k).src →
    (reads b e).rank=(reads b k).rank → e=k := by decide

theorem advance_back (x : Frame) (e : Fin 22) (src : (reads b e).src=x.1) :
    advance b (advance b x e) (reverseMove e)=x := by
  have cancel : element b e*element b (reverseMove e)=1 := by
    apply Subtype.ext; exact Equiv.ext (physical_cancel b e)
  apply Prod.ext ((inverse_types b e).2.2.trans src)
  change x.2*element b e*element b (reverseMove e)=x.2
  rw [mul_assoc,cancel,mul_one]

private theorem reference (b : Bool) (t : I4) :
    ∃ n,∃ V : Table (Fin n),∃ s,Valid b V ∧ V.tag s=t := by
  cases b with
  | false =>
    have h : Function.Surjective firstFour.tag := by unfold Function.Surjective; decide
    obtain ⟨s,e⟩ := h t; exact ⟨_,_,s,first_valid.1,e⟩
  | true =>
    have h : Function.Surjective firstFive.tag := by unfold Function.Surjective; decide
    obtain ⟨s,e⟩ := h t; exact ⟨_,_,s,first_valid.2,e⟩

theorem inside_solid (x : Frame) (r : I4) (inside : r≠3) :
    ∃ e,(reads b e).src=x.1 ∧ (reads b e).rank=r ∧ solidAt b (advance b x e)=solidAt b x := by
  obtain ⟨n,V,s,ok,tag⟩ := reference b x.1
  let f := (registered b V s ok).rootLabel
  let e := code b V s r
  have law := ok s r
  refine ⟨e,law.2.1.trans tag,law.2.2.1,?_⟩
  have sites := sites_stay f r inside
  change (element b e).val '' modelPoints b (V.tag (V.next s r))=id '' modelPoints b (V.tag s) at sites
  rw [image_id,tag,←law.2.2.2.1] at sites
  have h := send_hull (representation.motion (element b e)) (model_points_finite b (reads b e).dst)
  change (element b e).val '' pointHull (modelPoints b (reads b e).dst)=pointHull ((element b e).val '' _) at h
  rw [sites] at h
  have co := congrArg (fun B : Set Point=>x.2.val '' B) h
  dsimp only at co
  rw [image_image] at co
  exact co

def FaceIncidence (b : Bool) (P : I→MeasuredCell) :=
  ∀ x : Frames b P,∃! y : Frames b P,GeometricSeam b 3 x.val y.val

def Candidate (x : Frames b P) (r : I4) (e : Fin 22) :=
  (reads b e).src=x.val.1 ∧ (reads b e).rank=r ∧ solidAt b (advance b x.val e)∈nativeAtoms P

theorem unique_move (seams : FaceIncidence b P) (x : Frames b P) (r : I4) : ∃! e,Candidate x r e := by
  by_cases face : r=3
  · subst r
    obtain ⟨y,geo,unique⟩ := seams x
    let e := findCode b x.val.1 3 y.val.1
    obtain ⟨src,rk,tag,id⟩ := recognize_face_seam b x.val y.val geo
    refine ⟨e,⟨src,rk,id ▸ y.property⟩,?_⟩
    intro k ck
    let z : Frames b P := ⟨advance b x.val k,ck.2.2⟩
    have step := model_seam b x.val k ck.1
    rw [ck.2.1] at step
    have target := congrArg (fun f : Frames b P=>f.val.1) (unique z step)
    change (reads b k).dst=y.val.1 at target
    exact (lookup b k).symm.trans (by rw [ck.1,ck.2.1,target])
  · obtain ⟨e,src,rk,body⟩ := inside_solid (b:=b) x.val r face
    exact ⟨e,⟨src,rk,body.symm ▸ x.property⟩,fun k ck=>inner_only b k e (ck.2.1 ▸ face) (ck.1.trans src.symm) (ck.2.1.trans rk.symm)⟩

def moveCode (h : FaceIncidence b P) (x : Frames b P) (r : I4) := (unique_move h x r).exists.choose
theorem chosen (h : FaceIncidence b P) (x : Frames b P) (r : I4) : Candidate x r (moveCode h x r) :=
  (unique_move h x r).exists.choose_spec
def neighbor (h : FaceIncidence b P) (x : Frames b P) (r : I4) : Frames b P :=
  ⟨advance b x.val (moveCode h x r),(chosen h x r).2.2⟩

theorem reverse_code (h : FaceIncidence b P) (x : Frames b P) (r : I4) :
    moveCode h (neighbor h x r) r=reverseMove (moveCode h x r) := by
  let e := moveCode h x r
  have c := chosen h x r
  exact (unique_move h (neighbor h x r) r).unique (chosen ..)
    ⟨(inverse_types b e).1,(inverse_types b e).2.1.trans c.2.1,(advance_back x.val e c.1).symm ▸ x.property⟩

theorem neighbor_back (h : FaceIncidence b P) (x : Frames b P) (r : I4) :
    neighbor h (neighbor h x r) r=x := by
  apply Subtype.ext
  change advance b (advance b x.val _) (moveCode h (neighbor h x r) r)=_
  rw [reverse_code]; exact advance_back _ _ (chosen h x r).1

theorem neighbor_natural (h : FaceIncidence b P) (g : full P) (x : Frames b P) (r : I4) :
    neighbor h (act g x) r=act g (neighbor h x r) := by
  let e := moveCode h x r
  have c := chosen h x r
  let f := act g (neighbor h x r)
  have comp : advance b (act g x).val e=f.val := by
    exact Prod.ext rfl (mul_assoc g.val x.val.2 (element b e))
  have eq : moveCode h (act g x) r=e := (unique_move h _ _).unique (chosen ..)
    ⟨c.1,c.2.1,comp.symm ▸ f.property⟩
  exact Subtype.ext ((congrArg (advance b (act g x).val) eq).trans comp)

def table (h : FaceIncidence b P) : Table (States b P) where
  tag := Quotient.lift (fun x=>x.val.1) (by rintro x _ ⟨g,rfl⟩; rfl)
  next q r := Quotient.liftOn q (fun x=>state (neighbor h x r)) (by
    rintro x _ ⟨g,rfl⟩
    exact Quotient.sound ⟨g,(neighbor_natural h g x r).symm⟩)

theorem table_code (h : FaceIncidence b P) (x : Frames b P) (r : I4) :
    code b (table h) (state x) r=moveCode h x r := by
  have c := chosen h x r
  change findCode b x.val.1 r (reads b (moveCode h x r)).dst=_
  have id := lookup b (moveCode h x r)
  simpa only [c.1,c.2.1] using id 

theorem table_valid (h : FaceIncidence b P) : Valid b (table h) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    intro r
    change state (neighbor h (neighbor h x r) r)=state x ∧ _
    refine ⟨congrArg state (neighbor_back h x r),?_⟩
    change (reads b (code b (table h) (state x) r)).src=x.val.1 ∧
      (reads b (code b (table h) (state x) r)).rank=r ∧
      (reads b (code b (table h) (state x) r)).dst=(neighbor h x r).val.1 ∧
      code b (table h) (state (neighbor h x r)) r=reverseMove (code b (table h) (state x) r)
    rw [table_code,table_code]
    exact ⟨(chosen h x r).1,(chosen h x r).2.1,rfl,reverse_code h x r⟩

private theorem solid_act (g : full P) (x : Frames b P) :
    solidAt b (act g x).val=g.val.val '' solidAt b x.val := (image_image (fun p : Point=>g.val.val p) (fun p : Point=>x.val.2.val p) _).symm

def bit (h : FaceIncidence b P) (q : States b P) : Bool := by
  classical
  exact Quotient.liftOn q (fun x=>decide (sameOwner P (solidAt b x.val) (solidAt b (neighbor h x 3).val))) (by
    rintro x _ ⟨g,rfl⟩
    dsimp only
    rw [neighbor_natural,solid_act,solid_act]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact unmarked_preserves_deletion P P (representation.motion g.val) g.property _ _)

theorem bit_iff (h : FaceIncidence b P) (x : Frames b P) : bit h (state x)=true ↔
    ∃ i,solidAt b x.val∈(P i).pieces ∧ solidAt b (neighbor h x 3).val∈(P i).pieces := by
  classical
  exact decide_eq_true_iff

theorem bit_symmetric (h : FaceIncidence b P) (q : States b P) :
    bit h ((table h).next q 3)=bit h q := by
  induction q using Quotient.inductionOn with
  | _ x =>
    apply Bool.eq_iff_iff.mpr
    change (bit h (state (neighbor h x 3))=true ↔ bit h (state x)=true)
    rw [bit_iff,bit_iff,neighbor_back]
    exact exists_congr (fun _=>and_comm)

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.inside_solid
#print axioms SquareHex.MixedMoves.Canonical.unique_move
#print axioms SquareHex.MixedMoves.Canonical.table_valid
#print axioms SquareHex.MixedMoves.Canonical.bit_iff
#print axioms SquareHex.MixedMoves.Canonical.bit_symmetric
