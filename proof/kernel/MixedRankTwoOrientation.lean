import MixedQuotientRecords
import GeometricMotionOrientation

namespace SquareHex.MixedMoves.RankTwo
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable.Polygon
noncomputable section
set_option maxHeartbeats 600000

/-- The long-metric move from cube tag zero back to tag zero at rank two. -/
abbrev turn := element true 2
abbrev sites := site true 0
private abbrev swap23 : Equiv.Perm I4 := Equiv.swap 2 3

theorem permutes_sites (j : I4) : turn.val (sites j)=sites (swap23 j) := by
  apply inject_lift
  have h:=motion_columns true 2 j
  change unitLift (turn.val (sites j))=moved true 2 j at h
  rw [h]
  have raw : ∀ i j : I4,(reads true 2).cols j i=(if i=swap23 j then (1,0) else (0,0)) := by decide +kernel
  have c (i : I4) : coeff true 2 i j=(if i=swap23 j then 1 else 0) := by
    rw [coeff,raw];split <;> simp [zval,show (reads true 2).den=1 from rfl]
  change combine (fun i=>coeff true 2 i j) (frame true 0)=frame true 0 (swap23 j)
  simp [combine,c,ite_smul]

theorem swap_volume (p : Quad) : normVolume (p ∘ swap23) = -normVolume p := by
  change ((lifted p).submatrix swap23 id).det= -(lifted p).det
  rw [Matrix.det_permute,Equiv.Perm.sign_swap (by decide : (2:I4)≠3)]
  simp

private theorem nonzero_frame : normVolume sites ≠ 0 := by
  have rows : (lifted sites).row=frame true 0 := by
    funext i j
    fin_cases j <;> simp [lifted,Orientation.coord,frame,sites,unitLift,hom,four,div_eq_mul_inv,mul_comm]
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det (lifted sites)).mp
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  rw [rows]
  exact linearIndependent_of_top_le_span_of_card_eq_finrank (frame_spans true 0).ge (Module.finrank_pi ℝ).symm

theorem turn_reverses_volume (p : Quad) : normVolume (turn.val ∘ p) = -normVolume p := by
  have moved : turn.val ∘ sites=sites ∘ swap23 := funext permutes_sites
  have prod:=product_motion (representation.motion turn) sites p
  change normVolume (turn.val ∘ sites)*normVolume (turn.val ∘ p)=normVolume sites*normVolume p at prod
  rw [moved,swap_volume] at prod
  apply mul_left_cancel₀ nonzero_frame
  linarith

/-- Compare the determinant convention directly with the ordered Klein
tetrahedron predicate used in the original geometric quotient. -/
private theorem affine_sign (p : Quad) : 0<volume p ↔ orientation (p 1) (p 0) (p 2) (p 3) := by
  have e : volume p=det3 (difference (p 0).val (p 1).val)
      (difference (p 2).val (p 1).val) (difference (p 3).val (p 1).val) := by
    unfold volume
    rw [Matrix.det_succ_column _ 3,Fin.sum_univ_four]
    let minor (a b c : V) := a.x*b.y*c.z-a.x*b.z*c.y-a.y*b.x*c.z+a.y*b.z*c.x+a.z*b.x*c.y-a.z*b.y*c.x
    simp only [Matrix.det_fin_three]
    change (-1:ℝ)^3*1*minor (p 1).val (p 2).val (p 3).val+
      (-1:ℝ)^4*1*minor (p 0).val (p 2).val (p 3).val+
      (-1:ℝ)^5*1*minor (p 0).val (p 1).val (p 3).val+
      (-1:ℝ)^6*1*minor (p 0).val (p 1).val (p 2).val=_
    dsimp only [minor,det3,difference];ring
  exact e ▸ Iff.rfl

theorem proper_iff (g : GroupOfMotions) : preservesOrientation (representation.motion g) ↔
    Preserving (representation.motion g) := by
  constructor
  · intro h p
    exact (affine_sign _).trans ((h _ _ _ _).symm.trans (affine_sign p).symm)
  · intro h a b c d
    let p : Quad:=![b,a,c,d]
    exact (affine_sign p).symm.trans ((h p).symm.trans (affine_sign _))

theorem turn_reverses : ¬preservesOrientation (representation.motion turn) := by
  intro proper
  have h:=(proper_iff turn).mp proper sites
  have eq : 0< -normVolume sites ↔ 0<normVolume sites :=
    (turn_reverses_volume sites) ▸ ((normVolume_pos _).trans (h.trans (normVolume_pos sites).symm))
  rcases lt_or_gt_of_ne nonzero_frame with neg|pos
  · exact (not_lt_of_ge neg.le) (eq.mp (neg_pos.mpr neg))
  · exact (not_lt_of_ge (neg_nonpos.mpr pos.le)) (eq.mpr pos)

private theorem proper_of_same (g : GroupOfMotions) (same : normVolume (g.val ∘ sites)=normVolume sites) :
    preservesOrientation (representation.motion g) := by
  apply (proper_iff _).mpr
  intro p
  have h:=product_motion (representation.motion g) sites p
  change normVolume (g.val ∘ sites)*normVolume (g.val ∘ p)=_ at h
  rw [same] at h
  exact (normVolume_pos _).symm.trans ((mul_left_cancel₀ nonzero_frame h) ▸ (normVolume_pos p))

theorem proper_choice (g : GroupOfMotions) : preservesOrientation (representation.motion g) ∨
    preservesOrientation (representation.motion (g*turn)) := by
  rcases mul_self_eq_mul_self_iff.mp (product_motion (representation.motion g) sites sites) with same|opposite
  · exact Or.inl (proper_of_same g same)
  · apply Or.inr;apply proper_of_same
    have moved : (g*turn).val ∘ sites=(g.val ∘ sites) ∘ swap23 := funext fun i=>congrArg g.val (permutes_sites i)
    rw [moved,swap_volume];change -normVolume ((representation.motion g).toEquiv ∘ sites)=_
    rw [opposite,neg_neg]

end
end SquareHex.MixedMoves.RankTwo
#print axioms SquareHex.MixedMoves.RankTwo.permutes_sites
#print axioms SquareHex.MixedMoves.RankTwo.turn_reverses_volume
#print axioms SquareHex.MixedMoves.RankTwo.turn_reverses
#print axioms SquareHex.MixedMoves.RankTwo.proper_choice
