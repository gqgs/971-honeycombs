import E01RetainedDevelopment
import E01MaterialReachData
import Mathlib.Data.Set.Card

namespace SquareHex.E01Mass.Centered.Seams
open Set Census.Geometry SquareHex.KleinNearest
noncomputable section

private theorem crossing_point {w a} (x : Flag w a) (r : Fin 4) (ok : permits w x.val.1 r)
    {i j : Id} (member : j∈material (atState w (next w x.val.1 r))) (id : back (rowSeam w x.val.1 r) j=i) :
    (atFlag (cross x r ok)).point j=(atFlag x).point i := by
  obtain ⟨_,head_state,tail_state,letter,_⟩:=(bound_rows w x.val.1 r).mp ok
  change x.val.2.toEquiv ((MixedMoves.motion true (rowLetter w x.val.1 r)).toEquiv
    (archivePoint (atState w (next w x.val.1 r)) j))=x.val.2.toEquiv (archivePoint (atState w x.val.1) i)
  apply congrArg x.val.2.toEquiv
  rw [←letter,←head_state,←tail_state,←id]
  exact archive_step _ (show j∈material _ from tail_state.symm ▸ member)

/-- All old material entries are attained in the actual-motion orbit of any
root that reaches this flag. Each nonprototype entry descends strictly along
the archived neighbor rank to a physically equal material point. -/
theorem site_attained {w a} (x : Flag w a) {i : Id} (hi : i∈material (atState w x.val.1)) :
    (atFlag x).point i∈reachedSites w a := by
  have go (n : Nat) : ∀ (u : Flag w a) (v : Id),v∈material (atState w u.val.1) → depth w u.val.1 v=n →
      (atFlag u).point v∈reachedSites w a := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u v hv hn
      by_cases model : v∈model (atState w u.val.1)
      · exact subset_iUnion _ u (mem_image_of_mem _ (mem_image_of_mem _ model))
      · obtain ⟨ok,hj,back,lt⟩:=descending w u.val.1 v hv model
        let r:=predecessorRank w u.val.1 v
        let j:=predecessorSite w u.val.1 v
        let y:=cross u r ok
        have id : (atFlag y).point j=(atFlag u).point v:=crossing_point u r ok hj back
        rw [←id]
        exact ih _ (hn ▸ lt) y j hj rfl
  exact go _ x i hi rfl

/-- Equality with the full listed cloud at each of the 616 original roots,
and also in every returning frame of any word length. -/
theorem reached_exact {w a} (x : Flag w a) : reachedSites w a=(atFlag x).listed := by
  apply (reached_bound x).antisymm
  rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
  exact site_attained x hi

theorem exact_corners {w a} (x : Flag w a) :
    corners (body (reachedSites w a))=(atFlag x).listed := (reached_hull w a).2.1.trans (reached_exact x)

/-- In the 496 roots certified by singleton_roots, all constituent hulls
are the single original prototype and the reached union itself has exactly
that one intrinsically recovered atom. There is no convexity premise. -/
theorem single_development {w a} (hs : single w a=true) :
    let B:=body (atFlag (start w a)).vertices
    reachedUnion w a=B ∧ reachedAtoms w a={B} ∧ recovered (reachedUnion w a)={B} := by
  let o:=start w a;let k:=atState w a;let g:=(atFlag o).move
  change (material k).all (fun i=>decide (i∈model k))=true at hs
  have clouds : cloud k=proto k := by
    apply Subset.antisymm _ (model_sub k)
    rintro _ ⟨i,hi,rfl⟩
    exact mem_image_of_mem _ (of_decide_eq_true (List.all_eq_true.mp hs i hi))
  have V : reachedSites w a=(atFlag o).vertices := by
    rw [reached_exact o];change g.toEquiv '' cloud k = g.toEquiv '' proto k;rw [clouds]
  have finite : (proto k).Finite := (Set.toFinite {i : Id | i∈model k}).image _
  have cn : (corners (body (proto k))).Finite := by rw [corners_subcloud (model_sub k)];exact finite
  have equal : recovered (body (atFlag o).vertices)={body (atFlag o).vertices} := by
    change recovered (body (g.toEquiv '' proto k))={body (g.toEquiv '' proto k)}
    rw [←body_image g finite,←recovered_image g _ cn,recovered_atom,image_singleton]
  have atoms : reachedAtoms w a={body (atFlag o).vertices} := by
    apply Subset.antisymm
    · have h:=(reached_hull w a).2.2; simpa only [V,equal] using h
    · exact singleton_subset_iff.mpr (mem_range_self (f:=fun x : Flag w a=>body (atFlag x).vertices) o)
  have singleUnion : reachedUnion w a=body (atFlag o).vertices := by
    have e:=congrArg sUnion atoms
    simpa [reachedUnion,reachedAtoms,sUnion_range] using e
  exact ⟨singleUnion,atoms,singleUnion.symm ▸ equal⟩

/-- Converse to the single-root certificate. A foreign material ID actually
gives a second, physically distinct constituent somewhere in the retained orbit. -/
theorem single_iff (w : Fin 14) (a : Fin 44) :
    reachedAtoms w a={body (atFlag (start w a)).vertices} ↔ single w a=true := by
  constructor
  · intro eq
    let o:=start w a;let k:=atState w a;let g:=(atFlag o).move;let V:=(atFlag o).vertices
    have sub : reachedSites w a ⊆ body V := by
      rintro p hp;obtain ⟨y,hy⟩:=mem_iUnion.mp hp
      have z : body (atFlag y).vertices ∈ reachedAtoms w a := mem_range_self (f:=fun x : Flag w a=>body (atFlag x).vertices) y
      rw [eq] at z
      have same : body (atFlag y).vertices=body V:=z
      exact same ▸ (show p∈body (atFlag y).vertices from subset_convexHull ℝ _ (mem_image_of_mem _ hy))
    have hull : body (reachedSites w a)=body V := by
      apply Subset.antisymm
      · intro p hp
        exact convexHull_min (fun _ hx=>by obtain ⟨q,hq,rfl⟩:=hx;exact sub hq) (convex_convexHull ℝ (flat '' V)) hp
      · exact fun _ hp=>convexHull_mono (image_mono (subset_iUnion _ o)) hp
    have fp : (proto k).Finite := (Set.toFinite {i : Id | i∈model k}).image _
    have vert : corners (body V)=V := by
      change corners (body (g.toEquiv '' proto k))=_
      rw [←body_image g fp,←corners_image,corners_subcloud (model_sub k)];rfl
    have same := (exact_corners o).symm.trans ((congrArg corners hull).trans vert)
    change g.toEquiv '' cloud k=g.toEquiv '' proto k at same
    have inc := (image_subset_image_iff g.toEquiv.injective).mp same.le
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨j,hj,hp⟩:=inc (mem_image_of_mem (placement k) hi)
    have ij : j=i:=injective_material k ((certified k).1 _ hj) hi hp
    exact decide_eq_true (ij ▸ hj)
  · intro yes;exact (single_development yes).2.1

theorem multiple_iff (w : Fin 14) (a : Fin 44) :
    (∃ A∈reachedAtoms w a,A≠body (atFlag (start w a)).vertices) ↔ single w a=false := by
  classical
  let B:=body (atFlag (start w a)).vertices
  have base : B∈reachedAtoms w a:=mem_range_self (f:=fun x : Flag w a=>body (atFlag x).vertices) (start w a)
  constructor
  · rintro ⟨A,h,ne⟩
    cases val : single w a with
    | false=>rfl
    | true=>rw [(single_iff w a).mpr val] at h;exact False.elim (ne h)
  · intro zero;by_contra! bad
    have same : reachedAtoms w a={B} :=
      (show reachedAtoms w a⊆{B} from fun A h=>bad A h).antisymm (singleton_subset_iff.mpr base)
    have yes:=(single_iff w a).mp same;simp_all


theorem corner_count (w : Fin 14) (a : Fin 44) : (corners (body (reachedSites w a))).ncard=
    (material (atState w a)).toFinset.card := by
  let o:=start w a;let k:=atState w a
  rw [exact_corners o]
  change ((atFlag o).move.toEquiv '' (placement k '' {i | i∈material k})).ncard=_
  rw [ncard_image_of_injective _ (atFlag o).move.toEquiv.injective,ncard_image_of_injOn (injective_material k)]
  exact (show {i | i∈material k}=((material k).toFinset : Set Id) by ext;simp) ▸ ncard_coe_finset _

def physicalCount (n : Nat) := ((Finset.univ : Finset (Fin 14 × Fin 44)).filter
  fun p=>(corners (body (reachedSites p.1 p.2))).ncard=n).card
private def listCount (n : Nat) := ((Finset.univ : Finset (Fin 14 × Fin 44)).filter
  fun p=>(material (atState p.1 p.2)).toFinset.card=n).card
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem counted : listCount 8=280 ∧ listCount 12=216 ∧ listCount 18=48 ∧ listCount 24=72 := by decide +kernel

/-- Histogram of the actual unlabelled reached-site hulls over the 616
row/root choices. Its multiplicities count flags, not ambient classes. -/
theorem physical_corner_spectrum :
    physicalCount 8=280 ∧ physicalCount 12=216 ∧ physicalCount 18=48 ∧ physicalCount 24=72 := by
  simpa only [physicalCount,corner_count,listCount] using counted

end
end SquareHex.E01Mass.Centered.Seams
#print axioms SquareHex.E01Mass.Centered.Seams.site_attained
#print axioms SquareHex.E01Mass.Centered.Seams.reached_exact
#print axioms SquareHex.E01Mass.Centered.Seams.exact_corners
#print axioms SquareHex.E01Mass.Centered.Seams.single_development
#print axioms SquareHex.E01Mass.Centered.Seams.single_iff
#print axioms SquareHex.E01Mass.Centered.Seams.multiple_iff
#print axioms SquareHex.E01Mass.Centered.Seams.corner_count
#print axioms SquareHex.E01Mass.Centered.Seams.physical_corner_spectrum
