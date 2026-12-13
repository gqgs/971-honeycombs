import MixedQuotientRecords

/-! Homogeneous barycentric chamber cones in the measured four-site frame.
The rows are inward normals. The side proof uses the actual Lorentz lift of
each of the archive's 44 typed motions. -/
namespace SquareHex.MixedMoves.Panels
open Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon Set
noncomputable section

def weights : I4 → I4 → I4 → ℤ := ![
  ![![1,0,0,0],![1,1,0,0],![0,1,1,0],![-1,1,1,1]],
  ![![1,0,0,0],![1,1,0,0],![-1,1,1,0],![-3,2,2,1]],
  ![![1,0,0,0],![1,1,0,0],![0,1,1,0],![-3,2,1,2]],
  ![![1,0,0,0],![1,1,0,0],![0,1,1,0],![-3,1,2,2]]]

def normals : I4 → I4 → I4 → ℤ := ![
  ![![1,-1,1,1],![0,1,-1,0],![0,0,1,-1],![0,0,0,1]],
  ![![1,-1,2,1],![0,1,-1,0],![0,0,1,-2],![0,0,0,1]],
  ![![2,-2,2,4],![0,2,-2,-1],![0,0,2,-1],![0,0,0,1]],
  ![![2,-2,2,2],![0,2,-2,1],![0,0,2,-2],![0,0,0,1]]]

def scale (t : I4) : ℤ := if t<2 then 1 else 2
private theorem dual_table : ∀ t r j, (∑ i,normals t r i*weights t j i)=
    if r=j then scale t else 0 := by decide
private theorem scale_pos (t : I4) : 0<(scale t:ℝ) := by unfold scale; split <;> norm_num

def basis (b : Bool) (t : I4) : Module.Basis I4 ℝ R4 :=
  basisOfTopLeSpanOfCardEqFinrank (frame b t) (frame_spans b t).ge (by simp)

def ray (b : Bool) (t j : I4) := combine (fun i=>(weights t j i:ℝ)) (frame b t)
def wall (b : Bool) (t r : I4) : R4 →ₗ[ℝ] ℝ :=
  ∑ i,(normals t r i:ℝ) • (basis b t).coord i

theorem evaluate (b : Bool) (t r : I4) (c : I4→ℝ) :
    wall b t r (combine c (frame b t))=∑ i,(normals t r i:ℝ)*c i := by
  have eq : frame b t=(basis b t : I4→R4) := (coe_basisOfTopLeSpanOfCardEqFinrank ..).symm
  rw [eq]
  simp [combine,wall,Module.Basis.coord_apply,Finset.sum_apply,Finsupp.single_apply,smul_eq_mul,
    mul_comm]

theorem wall_ray (b : Bool) (t r j : I4) :
    wall b t r (ray b t j)=if r=j then (scale t:ℝ) else 0 := by
  rw [ray,evaluate]; exact_mod_cast dual_table t r j

def cone (v : I4→R4) : Set R4 := {z | ∃ c : I4→ℝ,(∀ j,0≤c j) ∧ combine c v=z}
def panel (v : I4→R4) (r : I4) : Set R4 :=
  {z | ∃ c : I4→ℝ,(∀ j,0≤c j) ∧ c r=0 ∧ combine c v=z}

theorem wall_combination (b : Bool) (t r : I4) (c : I4→ℝ) :
    wall b t r (combine c (ray b t))=c r*(scale t:ℝ) := by
  simp [combine,wall_ray,smul_eq_mul,mul_ite]

private theorem independent (b : Bool) (t : I4) : LinearIndependent ℝ (ray b t) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  change combine c (ray b t)=0 at hc
  have h := wall_combination b t j c
  rw [hc,map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (scale_pos t).ne'

/-- Four genuine Lorentz-coordinate halfspaces cut out the entire cone. -/
theorem halfspaces (b : Bool) (t : I4) (z : R4) :
    z∈cone (ray b t) ↔ ∀ r,0≤wall b t r z := by
  constructor
  · rintro ⟨c,h,rfl⟩ r
    rw [wall_combination]; exact mul_nonneg (h r) (scale_pos t).le
  · intro h
    let B := basisOfTopLeSpanOfCardEqFinrank (ray b t)
      ((independent b t).span_eq_top_of_card_eq_finrank' (by simp)).ge (by simp)
    have val : (B : I4→R4)=ray b t := coe_basisOfTopLeSpanOfCardEqFinrank ..
    have eq : combine (B.repr z) (ray b t)=z := by
      rw [←val]; exact B.sum_repr z
    refine ⟨B.repr z,fun j=>?_,eq⟩
    have prod := h j
    rw [←eq,wall_combination] at prod
    exact nonneg_of_mul_nonneg_left prod (scale_pos t)

def placedRay (b : Bool) (e : Fin 22) (j : I4) :=
  motionLift (motion b e) (ray b (reads b e).dst j)
def imageNum (b : Bool) (e : Fin 22) (j i : I4) : Z :=
  let m := reads b e
  zsum (fun k=>zscale (weights m.dst j k) (m.cols k i))
def sideNum (b : Bool) (e : Fin 22) : Z :=
  let m := reads b e
  zsum (fun i=>zscale (normals m.src m.rank i) (imageNum b e m.rank i))

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
private theorem same_table : ∀ b e j i, j≠(reads b e).rank →
    imageNum b e j i=((reads b e).den*weights (reads b e).src j i,0) := by
  intro b e; cases b <;> fin_cases e <;> decide +revert
private theorem side_table : ∀ b e, let n := sideNum b e
    n.1+(if b then 5 else 4)*n.2<0 ∧ n.1+(if b then 6 else 5)*n.2<0 := by
  intro b e; cases b <;> fin_cases e <;> decide

private theorem value_sum (b : Bool) (f : I4→Z) :
    zval b (zsum f)=∑ i,zval b (f i) := by simp [zval,zsum,Fin.sum_univ_four]; ring

theorem placed_coordinates (b : Bool) (e : Fin 22) (j : I4) :
    placedRay b e j=combine (fun i=>zval b (imageNum b e j i)/(reads b e).den)
      (frame b (reads b e).src) := by
  let m := reads b e
  have mv (i) : motionLift (motion b e) (frame b m.dst i)=moved b e i :=
    (motion_lift ..).trans (motion_columns ..)
  change motionLift (motion b e) (combine _ (frame b m.dst))=combine _ (frame b m.src)
  simp only [combine,map_sum,map_smul,mv,moved,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [imageNum,value_sum,div_eq_mul_inv,Finset.sum_mul,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [zval_scale,coeff,div_eq_mul_inv,mul_assoc,m]

theorem shared_rays (b : Bool) (e : Fin 22) (j : I4) (h : j≠(reads b e).rank) :
    placedRay b e j=ray b (reads b e).src j := by
  rw [placed_coordinates,ray]
  congr 1; funext i
  rw [same_table _ _ _ _ h]
  have nz : ((reads b e).den:ℝ)≠0 := by exact_mod_cast (tables_den.1 b e).ne'
  simp [zval,nz]

private theorem side_negative (b : Bool) (e : Fin 22) : zval b (sideNum b e)<0 := by
  let n := sideNum b e
  have h := side_table b e
  have bounds (lo hi : ℝ) (a v x : ℝ) (hl : lo≤x) (hu : x≤hi)
      (ha : a+lo*v<0) (hb : a+hi*v<0) : a+v*x<0 := by
    by_cases pos : 0≤v
    · nlinarith [mul_nonneg pos (sub_nonneg.mpr hu)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge pos)) (sub_nonneg.mpr hl)]
  cases b <;> change (n.1:ℝ)+n.2*Real.sqrt _<0
  · apply bounds 4 5
    · norm_num [rad,Real.le_sqrt]
    · norm_num [rad,Real.sqrt_le_left]
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  · apply bounds 5 6
    · norm_num [rad,Real.le_sqrt]
    · norm_num [rad,Real.sqrt_le_left]
    · exact_mod_cast h.1
    · exact_mod_cast h.2

theorem opposite_ray (b : Bool) (e : Fin 22) :
    wall b (reads b e).src (reads b e).rank (placedRay b e (reads b e).rank)<0 := by
  rw [placed_coordinates,evaluate]
  have eq : zval b (sideNum b e)=∑ i,(normals (reads b e).src (reads b e).rank i:ℝ)*
      zval b (imageNum b e (reads b e).rank i) := by simp [sideNum,value_sum,zval_scale]
  have pos : 0<((reads b e).den:ℝ) := by exact_mod_cast tables_den.1 b e
  have h := div_neg_of_neg_of_pos (side_negative b e) pos
  rw [eq,div_eq_mul_inv,Finset.sum_mul] at h
  simpa only [div_eq_mul_inv,mul_assoc] using h

/-- The closed cones of the two measured placements meet in their complete
common panel. Their fourth rays lie strictly on opposite sides. -/
theorem panel_intersection (b : Bool) (e : Fin 22) :
    let m := reads b e
    cone (ray b m.src) ∩ cone (placedRay b e)=panel (ray b m.src) m.rank := by
  let m := reads b e
  let L := wall b m.src m.rank
  have vals (j) : L (placedRay b e j)=if j=m.rank then L (placedRay b e m.rank) else 0 := by
    split_ifs with hj
    · rw [hj]
    · rw [shared_rays b e j hj]; exact (wall_ray ..).trans (if_neg (Ne.symm hj))
  ext z
  constructor
  · rintro ⟨⟨c,hc,eq⟩,⟨v,hv,ev⟩⟩
    have p := wall_combination b m.src m.rank c
    rw [eq] at p
    have n : L z=v m.rank*L (placedRay b e m.rank) := by
      rw [←ev]; simp only [combine,map_sum,map_smul,smul_eq_mul]
      apply Finset.sum_eq_single m.rank
      · intro j _ hj; rw [vals j,if_neg hj,mul_zero]
      · simp
    have neg : L (placedRay b e m.rank)<0 := opposite_ray ..
    have van : c m.rank=0 := by
      have sign := mul_nonpos_of_nonneg_of_nonpos (hv m.rank) neg.le
      change L z=_ at p
      rw [←n,p] at sign
      by_contra ne
      exact (not_lt_of_ge sign) (mul_pos (lt_of_le_of_ne (hc _) (Ne.symm ne)) (scale_pos _))
    exact ⟨c,hc,van,eq⟩
  · rintro ⟨c,hc,zero,eq⟩
    refine ⟨⟨c,hc,eq⟩,⟨c,hc,?_⟩⟩
    rw [←eq]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j=m.rank
    · rw [hj,zero,zero_smul,zero_smul]
    · rw [shared_rays _ _ _ hj]

end
end SquareHex.MixedMoves.Panels
#print axioms SquareHex.MixedMoves.Panels.halfspaces
#print axioms SquareHex.MixedMoves.Panels.shared_rays
#print axioms SquareHex.MixedMoves.Panels.panel_intersection
