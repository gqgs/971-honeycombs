import MixedAtomicCorrespondence
import MixedTemplateSeparation

namespace SquareHex.MixedMoves.Marked.NativeWalls
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon KleinFans Template Internal
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

/-- Pull a covector back from the current flag coordinates to the neighboring flag. -/
def Pull (b : Bool) (e : Fin 22) (p q : Col) := ∀ j,
  zdot b p ((reads b e).cols j)=zscale (reads b e).den (q j)
instance (b : Bool) (e : Fin 22) (p q : Col) : Decidable (Pull b e p q) := by unfold Pull;infer_instance

private theorem pull_sound {b : Bool} {e : Fin 22} {p q : Col} (h : Pull b e p q) (v : R4) :
    linearRow b (reads b e).src p (linearPlacement (element b e) v)=linearRow b (reads b e).dst q v := by
  let dst := (reads b e).dst
  have eq : frame b dst=(Panels.basis b dst : I4→R4) := (coe_basisOfTopLeSpanOfCardEqFinrank ..).symm
  have hm : (linearRow b (reads b e).src p).comp (linearPlacement (element b e)).toLinearMap=linearRow b dst q := by
    apply (Panels.basis b dst).ext
    intro j
    change linearRow b (reads b e).src p (linearPlacement (element b e) (Panels.basis b dst j))=_
    rw [←congrFun eq j]
    have image : linearPlacement (element b e) (frame b dst j)=moved b e j :=
      (motion_lift (motion b e) _).trans (motion_columns b e j)
    rw [image,moved,row_apply]
    have rhs : linearRow b dst q (frame b dst j)=zval b (q j) := by
      rw [eq];simp [linearRow,Module.Basis.coord_apply,Finsupp.single_apply,Finset.sum_apply,smul_eq_mul]
    rw [rhs]
    have hz:=congrArg (zval b) (h j)
    rw [zval_dot,zval_scale] at hz
    simp only [coeff,div_eq_mul_inv,←mul_assoc,←Finset.sum_mul]
    rw [←div_eq_mul_inv]
    apply (div_eq_iff (show ((reads b e).den:ℝ)≠0 by exact_mod_cast (tables_den.1 b e).ne')).mpr
    simpa [mul_comm] using hz
  exact DFunLike.congr_fun hm v

def wallCode (d : ℕ) (t : I4) : Col := fun i=>((d:ℤ)*Panels.normals t 3 i,0)
private theorem wallCode_spec (b : Bool) (d : ℕ) (t : I4) :
    linearRow b t (wallCode d t)=(d:ℝ) • Panels.wall b t 3 := by
  simp [linearRow,wallCode,Panels.wall,Finset.smul_sum,smul_smul,zval]

def Side (b : Bool) (t : I4) (p : Col) := ∀ j : I4, nonnegative b (zdot b p (fun i=>(Panels.weights t j i,0)))
instance (b : Bool) (t : I4) (p : Col) : Decidable (Side b t p) := by unfold Side nonnegative;infer_instance
private theorem side_sound {b : Bool} {t : I4} {p : Col} (h : Side b t p) (j : I4) :
    0≤linearRow b t p (Panels.ray b t j) := by
  have hz:=nonneg_sound (h j)
  rw [Panels.ray,row_apply]
  rw [zval_dot] at hz
  simpa only [zval,Int.cast_zero,zero_mul,add_zero] using hz

variable {S : Type*} {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
/-- A finite family of inward supporting covectors at each state, checked on
the actual chamber rays, with a positive common scale for root facet normals. -/
structure Bank (S : Type*) where
  size : S→Nat
  coeffs : (a : S)→Fin (size a)→Col
  root : S→Nat
  next : (a : S)→Fin (size a)→I4→Nat
  scale : Nat

def Bank.Check (C : Bank S) (b : Bool) (T : Table S) (m : S→Bool) : Prop :=
  0<C.scale ∧ (∀ a,m a=false → ∃ h : C.root a<C.size a,∀ j,C.coeffs a ⟨C.root a,h⟩ j=wallCode C.scale (T.tag a) j) ∧
    (∀ a i,Side b (T.tag a) (C.coeffs a i)) ∧ ∀ a i r,r≠3 ∨ m a=true →
       ∃ h : C.next a i r<C.size (T.next a r),
         Pull b (code b T a r) (C.coeffs a i) (C.coeffs (T.next a r) ⟨_,h⟩)
instance [Fintype S] (C : Bank S) (b : Bool) (T : Table S) (m : S→Bool) : Decidable (C.Check b T m) := by
  unfold Bank.Check;infer_instance

private def placed (x : FlagLabel T s ok) (p : Col) : R4→ₗ[ℝ] ℝ :=
  (linearRow b (T.tag x.val.1) p).comp (linearPlacement x.val.2).symm.toLinearMap
private theorem across (x : FlagLabel T s ok) (r : I4) {p q : Col}
    (h : Pull b (code b T x.val.1 r) p q) : placed x p=placed ((registered b T s ok).cross x r) q := by
  let e := code b T x.val.1 r
  have sr := (ok x.val.1 r).2.1
  have ds := (ok x.val.1 r).2.2.2.1
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (linearPlacement (x.val.2*element b e)).surjective v
  change linearRow b (T.tag x.val.1) p ((linearPlacement x.val.2).symm (linearPlacement (x.val.2*element b e) u))=
    linearRow b (T.tag (T.next x.val.1 r)) q ((linearPlacement (x.val.2*element b e)).symm (linearPlacement (x.val.2*element b e) u))
  rw [LinearEquiv.symm_apply_apply,compose_ray,LinearEquiv.symm_apply_apply,←sr,←ds]
  exact pull_sound h u

theorem supported {m : S→Bool} (C : Bank S) (cert : C.Check b T m) :
    supportedCuts (s:=s) (ok:=ok) m := by
  intro x off p hp
  obtain ⟨y,path,inside⟩:=hp
  obtain ⟨hk,root⟩:=cert.2.1 x.val.1 off
  let k : Fin (C.size x.val.1) := ⟨C.root x.val.1,hk⟩
  have travel : ∃ i : Fin (C.size y.val.1),placed x (C.coeffs x.val.1 k)=placed y (C.coeffs y.val.1 i) := by
    clear inside
    induction path with
    | refl=>exact ⟨k,rfl⟩
    | tail _ edge ih=>
      obtain ⟨r,rfl,allow⟩:=edge
      obtain ⟨i,prior⟩:=ih
      obtain ⟨bound,step⟩:=cert.2.2.2 _ i r allow
      exact ⟨⟨_,bound⟩,prior.trans (across _ r step)⟩
  obtain ⟨i,eq⟩:=travel
  obtain ⟨c,nonneg,sum⟩:=(domain_label y p).mp inside
  have inSide : 0≤placed y (C.coeffs y.val.1 i) (sectionMap (flat p)) := by
    rw [←sum,combine,map_sum]
    apply Finset.sum_nonneg
    intro j _
    rw [map_smul,smul_eq_mul]
    apply mul_nonneg (nonneg j)
    change 0≤linearRow b _ _ ((linearPlacement y.val.2).symm (linearPlacement y.val.2 _))
    rw [LinearEquiv.symm_apply_apply]
    exact side_sound (cert.2.2.1 _ i) j
  rw [←eq] at inSide
  change 0≤linearRow b _ _ ((linearPlacement x.val.2).symm _) at inSide
  rw [show C.coeffs x.val.1 k=wallCode C.scale (T.tag x.val.1) from funext root,wallCode_spec] at inSide
  change 0≤(C.scale:ℝ)*((atLabel x).form 3 (sectionMap (flat p))) at inSide
  exact nonneg_of_mul_nonneg_right inSide (by exact_mod_cast cert.1 : (0:ℝ)<C.scale)

theorem physical_bits [Finite S] (packets : ∀ a r,Nonempty (Packet b T a r)) {m : S→Bool}
    (sym : erasedSymmetric (V:=T) m) (C : Bank S) (cert : C.Check b T m) (x : FlagLabel T s ok) :
    m x.val.1=true ↔ commonBody m x ((registered b T s ok).cross x 3) :=
  bit_iff_common packets m sym (supported C cert) x
end
end SquareHex.MixedMoves.Marked.NativeWalls
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.supported
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.physical_bits
