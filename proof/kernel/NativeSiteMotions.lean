import NativeMotionLifts
import NativeGroupingRecovery

/-! Equivariance of the actual chamber sites under an ambient motion
carrying the native body and its measured physical edges. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section
variable {I J : Type*} [Finite I] [Finite J] (C : CellData I) (D : CellData J)

def MeasuredMotion (g : Motion) := (∀ p, flat p∈nativeBody C ↔ flat (g.toEquiv p)∈nativeBody D) ∧
  ∀ u v, Edge C u v ↔ Edge D (g.toEquiv u) (g.toEquiv v)

omit [Finite I] [Finite J] in
theorem measured_inv {g : Motion} (h : MeasuredMotion C D g) : MeasuredMotion D C g.inv := by
  refine ⟨fun p=>?_,fun u v=>?_⟩
  · simpa only [Motion.inv,Equiv.apply_symm_apply] using (h.1 (g.toEquiv.symm p)).symm
  · simpa only [Motion.inv,Equiv.apply_symm_apply] using (h.2 (g.toEquiv.symm u) (g.toEquiv.symm v)).symm

private theorem image_key (g : Motion) (u v : Point) :
    motionLift g '' key u v=key (g.toEquiv u) (g.toEquiv v) := by
  simp [key,image_insert_eq,motion_delta]

def moveWall {g : Motion} (h : MeasuredMotion C D g) (w : Walls C) : Walls D :=
  ⟨motionLift g '' w.val, by
    obtain ⟨u,v,ed,e⟩ := w.property
    exact ⟨_,_,(h.2 _ _).mp ed,e ▸ (image_key g u v).symm⟩⟩

omit [Finite I] [Finite J] in
private theorem inverse_wall {g : Motion} (h : MeasuredMotion C D g) (w : Walls C) :
    moveWall D C (measured_inv C D h) (moveWall C D h w)=w := by
  apply Subtype.ext
  change motionLift g.inv '' (motionLift g '' w.val)=w.val
  obtain ⟨u,v,_,eq⟩ := w.property
  rw [←eq,image_key,image_key]; simp [Motion.inv]

def wallEquiv {g : Motion} (h : MeasuredMotion C D g) : Walls C ≃ Walls D where
  toFun := moveWall C D h
  invFun := moveWall D C (measured_inv C D h)
  left_inv := inverse_wall C D h
  right_inv := inverse_wall D C (measured_inv C D h)

omit [Finite I] in
private theorem normal_at (w : Walls C) : normal C w∈w.val := by
  rw [←w.property.choose_spec.choose_spec.2]
  exact Set.mem_insert _ _

omit [Finite I] [Finite J] in
private theorem wall_compat {g : Motion} (h : MeasuredMotion C D g) (w : Walls C) :
    aligned (motionLift g (normal C w)) (normal D (wallEquiv C D h w)) := by
  let z := wallEquiv C D h w
  have m : motionLift g (normal C w)∈z.val := mem_image_of_mem _ (normal_at C w)
  rw [←z.property.choose_spec.choose_spec.2] at m
  exact m

omit [Finite I] in
private theorem probe_move (g : Motion) (w : Walls C) (x : Point) :
    lor (motionLift g (normal C w)) (unitLift (g.toEquiv x))=probe C w x := by
  let u := w.property.choose
  let v := w.property.choose_spec.choose
  change lor (motionLift g (delta u v)) (unitLift (g.toEquiv x))=value (row u v) x
  rw [motion_delta,show lor (delta _ _) (unitLift (g.toEquiv x))=value (row _ _) _ from rfl,
    wall_value,wall_value,pairing_motion,pairing_motion]

def offWalls (x : Point) := ∀ w, probe C w x≠0

private theorem signed_push {g : Motion} (h : MeasuredMotion C D g) {x : Point} (off : offWalls C x) :
    offWalls D (g.toEquiv x) ∧ motionLift g (signedSum C x)=signedSum D (g.toEquiv x) := by
  classical
  let e := wallEquiv C D h
  have each (w : Walls C) : probe D (e w) (g.toEquiv x)≠0 ∧
      motionLift g (contribution C w x)=contribution D (e w) (g.toEquiv x) := by
    let z := e w
    have v := probe_move C g w x
    change lor _ _=probe C w x at v
    rcases wall_compat C D h w with same|neg
    · rw [same] at v
      change probe D (e w) (g.toEquiv x)=probe C w x at v
      refine ⟨v ▸ off w,?_⟩
      simp only [contribution,map_smul,same,v]
      rfl
    · rw [neg,lor_neg_left] at v
      change -probe D (e w) (g.toEquiv x)=probe C w x at v
      have opp : probe D (e w) (g.toEquiv x)= -probe C w x := by linarith only [v]
      refine ⟨opp ▸ neg_ne_zero.mpr (off w),?_⟩
      rcases lt_or_gt_of_ne (off w) with lo|hi
      · simp [contribution,map_smul,neg,opp,lo,lo.not_gt,e]
      · simp [contribution,map_smul,neg,opp,hi,hi.not_gt,e]
  refine ⟨fun w=>(e.apply_symm_apply w ▸ (each (e.symm w)).1),?_⟩
  letI : Fintype (Walls C) := Fintype.ofFinite _
  letI : Fintype (Walls D) := Fintype.ofFinite _
  unfold signedSum
  rw [map_sum]
  exact Fintype.sum_equiv e _ _ (fun w=>(each w).2)

omit [Finite I] in
private theorem chamber_sign {x : Point} {s} (h : flat x∈chamber C s) : s=signAt C x ∧ offWalls C x := by
  have all (w) : s w=signAt C x w ∧ probe C w x≠0 := by
    have pos := h.2 w
    cases eq : s w <;> simp [SquareHex.Zone.oriented,eq,wall_measure,signAt,(radius_pos x)] at pos ⊢
    · exact ⟨pos.le,pos.ne'⟩
    · have neg := neg_of_mul_neg_left pos (radius_pos x).le
      exact ⟨neg,neg.ne⟩
  exact ⟨funext (fun w=>(all w).1),fun w=>(all w).2⟩

private theorem point_site (a x : Point) : chamberSite C a (signAt C x)=unitLift a+(signedSum C x-signedSum C a) := by
  classical
  letI : Fintype (Walls C) := Fintype.ofFinite _
  have term (w : Walls C) :
      (if signAt C x w then (1:ℝ) else -1) • halfNormal C w=contribution C w x := by
    by_cases n : probe C w x<0 <;> simp [signAt,n,halfNormal,contribution,smul_smul]
  unfold chamberSite SquareHex.Zone.site
  simp_rw [term]
  change unitLift a-signedSum C a+signedSum C x=_
  abel

private theorem site_test {a : Point} (base : Vertex C a) (x : Point) :
    x∈physicalSites C a ↔ flat x∈nativeBody C ∧ offWalls C x ∧ unitLift x=unitLift a+(signedSum C x-signedSum C a) := by
  constructor
  · rintro ⟨s,ok,e⟩
    have h := native_site_in_chamber C base ok e
    obtain ⟨rfl',off⟩ := chamber_sign C h
    exact ⟨h.1,off,e.symm.trans (rfl' ▸ point_site C a x)⟩
  · rintro ⟨inside,off,eq⟩
    refine ⟨signAt C x,⟨flat x,inside,?_⟩,(point_site C a x).trans eq.symm⟩
    intro w
    rcases lt_or_gt_of_ne (off w) with lo|hi
    · simpa [signAt,lo,SquareHex.Zone.oriented,wall_measure] using mul_neg_of_neg_of_pos lo (radius_pos x)
    · simpa [signAt,hi.not_gt,SquareHex.Zone.oriented,wall_measure] using mul_pos hi (radius_pos x)

private theorem site_forward {g : Motion} (h : MeasuredMotion C D g) {a : Point} (base : Vertex C a)
    (ba : Vertex D (g.toEquiv a)) {x : Point} (mem : x∈physicalSites C a) : g.toEquiv x∈physicalSites D (g.toEquiv a) := by
  obtain ⟨inside,off,eq⟩ := (site_test C base x).mp mem
  obtain ⟨away,fx⟩ := signed_push C D h off
  have fa := (signed_push C D h (chamber_sign C (actual_chamber C base)).2).2
  apply (site_test D ba _).mpr
  refine ⟨(h.1 _).mp inside,away,?_⟩
  simpa only [map_add,map_sub,motion_lift,fx,fa] using congrArg (motionLift g) eq

theorem physical_sites_motion {g : Motion} (h : MeasuredMotion C D g) {a : Point} (base : Vertex C a)
    (ba : Vertex D (g.toEquiv a)) : g.toEquiv '' physicalSites C a=physicalSites D (g.toEquiv a) := by
  ext x
  obtain ⟨v,rfl⟩ := g.toEquiv.surjective x
  constructor
  · rintro ⟨z,hz,e⟩
    exact g.toEquiv.injective e ▸ site_forward C D h base ba hz
  · intro mem
    have vbase : Vertex C (g.inv.toEquiv (g.toEquiv a)) := by simpa [Motion.inv] using base
    have hz := site_forward D C (measured_inv C D h) ba vbase mem
    exact ⟨v,by simpa [Motion.inv] using hz,rfl⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.physical_sites_motion
