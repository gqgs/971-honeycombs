import PolygonDevelopment

namespace FreeInventory.Variable.Polygon
open Census Census.Geometry Census.Geometry.Orientation Census.Projective Real
noncomputable section

local notation "Bₗ" => Projective.form

private theorem symmB (u v : R4) : Bₗ u v=Bₗ v u := by
  unfold Projective.form; apply Finset.sum_congr rfl; intro _ _; ring

private theorem subB (a b c : R4) : Bₗ (a-b) c=Bₗ a c-Bₗ b c := by
  unfold Projective.form; rw [←Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro _ _; dsimp; ring

private theorem scaleB (a : ℝ) (u v : R4) : Bₗ (a • u) v=a*Bₗ u v := by
  unfold Projective.form; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; dsimp; ring

private theorem subR (a b c : R4) : Bₗ a (b-c)=Bₗ a b-Bₗ a c := by rw [symmB,subB,symmB b,symmB c]
private theorem scaleR (a : ℝ) (u v : R4) : Bₗ u (a • v)=a*Bₗ u v := by rw [symmB,scaleB,symmB v]

private theorem unitB (p : Point) : Bₗ (unitLift p) (unitLift p)=1 := (lift_pair p p).trans (pair_self p)

private theorem norm_form (v : R4) : Bₗ v v=(v 3)^2-7*((v 0)^2+(v 1)^2+(v 2)^2) := by
  simp [Projective.form,Fin.sum_univ_four,weight]; ring

private theorem nz_time {v : R4} (hv : Bₗ v v=1) : v 3≠0 := by
  rw [norm_form] at hv; intro zero; rw [zero] at hv
  nlinarith only [hv,sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

private def projVec (v : R4) : V := ⟨v 0/v 3,v 1/v 3,v 2/v 3⟩

private theorem norm_proj {v : R4} (hv : Bₗ v v=1) :
    1-7*(projVec v).dot (projVec v)=1/(v 3)^2 := by
  have nz:=nz_time hv
  rw [norm_form] at hv; dsimp [V.dot,projVec]; field_simp [nz]; nlinarith only [hv]

def materialize (v : R4) (h : Bₗ v v=1) : Point :=
  ⟨projVec v,sub_pos.mp ((norm_proj h).symm ▸ one_div_pos.mpr (sq_pos_of_ne_zero (nz_time h)))⟩

private theorem proj_hom (v : R4) (h : Bₗ v v=1) (j : Fin 4) :
    hom (materialize v h).val j=v j/v 3 := by
  fin_cases j <;> simp [materialize,projVec,hom,four,nz_time h]

theorem materialize_lift (p : Point) : materialize (unitLift p) (unitB p)=p := by
  apply flat_inj; apply Prod.ext <;> first | apply Prod.ext | skip
  all_goals dsimp [flat,xyz,materialize,projVec,unitLift,hom,four] <;> field_simp [(radius_pos p).ne']

theorem inject_lift : Function.Injective unitLift := by
  intro p q eq
  have h : materialize (unitLift p) (unitB p)=materialize (unitLift q) (unitB q) := by
    exact Subtype.ext (congrArg projVec eq)
  simpa [materialize_lift] using h

private theorem lift_proj (v : R4) (hv : Bₗ v v=1) :
    ∃ t : ℝ, t≠0 ∧ unitLift (materialize v hv)=t • v := by
  let t:=(v 3*radius (materialize v hv))⁻¹
  refine ⟨t,inv_ne_zero (mul_ne_zero (nz_time hv) (radius_pos _).ne'),?_⟩
  funext j
  change hom _ j/radius _=t*v j
  rw [proj_hom]; dsimp [t]; ring

private theorem project_multiple {u v : R4} (hu : Bₗ u u=1) (hv : Bₗ v v=1)
    {t : ℝ} (nt : t≠0) (eq : u=t • v) : materialize u hu=materialize v hv := by
  apply flat_inj
  change ((u 0/u 3),(u 1/u 3),(u 2/u 3))=((v 0/v 3),(v 1/v 3),(v 2/v 3))
  rw [eq]; simp [mul_div_mul_left,nt]

private def mirror (n v : R4) : R4 := v-(2*Bₗ v n/Bₗ n n) • n

private theorem mirror_metric (n : R4) (hn : Bₗ n n≠0) (v w : R4) :
    Bₗ (mirror n v) (mirror n w)=Bₗ v w := by
  simp only [mirror,subB,subR,scaleB,scaleR,symmB n w]
  field_simp [hn]; ring

private theorem mirror_twice (n : R4) (hn : Bₗ n n≠0) (v : R4) : mirror n (mirror n v)=v := by
  have eq : Bₗ (mirror n v) n= -Bₗ v n := by simp only [mirror,subB,scaleB]; field_simp [hn]; ring
  change mirror n v-(2*Bₗ (mirror n v) n/Bₗ n n) • n=v
  rw [eq]
  funext j
  change v j-2*Bₗ v n/Bₗ n n*n j-2*(-Bₗ v n)/Bₗ n n*n j=v j
  ring

private theorem mirror_smul (n : R4) (s : ℝ) (u : R4) : mirror n (s • u)=s • mirror n u := by
  unfold mirror; rw [scaleB]; funext j; dsimp; ring

private def flipPoint (n : R4) (hn : Bₗ n n≠0) (p : Point) :=
  materialize (mirror n (unitLift p)) ((mirror_metric n hn _ _).trans (unitB p))

private theorem flip_twice (n : R4) (hn : Bₗ n n≠0) (p : Point) : flipPoint n hn (flipPoint n hn p)=p := by
  have h:=(mirror_metric n hn (unitLift p) _).trans (unitB p)
  obtain ⟨t,nt,e⟩:=lift_proj _ h
  change unitLift (flipPoint n hn p)=_ at e
  calc
    _ = materialize (unitLift p) (unitB p) := by
      apply project_multiple _ _ nt
      rw [e,mirror_smul,mirror_twice n hn]
    _ = p := materialize_lift _

private theorem flip_metric (n : R4) (hn : Bₗ n n≠0) (p q : Point) :
    coshSq (flipPoint n hn p) (flipPoint n hn q)=coshSq p q := by
  obtain ⟨a,_,pa⟩:=lift_proj _ ((mirror_metric n hn (unitLift p) _).trans (unitB p))
  obtain ⟨b,_,qb⟩:=lift_proj _ ((mirror_metric n hn (unitLift q) _).trans (unitB q))
  change unitLift (flipPoint n hn p)=_ at pa
  change unitLift (flipPoint n hn q)=_ at qb
  have sq (u : Point) (c : ℝ) (hc : unitLift (flipPoint n hn u)=c • mirror n (unitLift u)) : c^2=1 := by
    have h:=unitB (flipPoint n hn u)
    rw [hc,scaleB,scaleR,mirror_metric n hn,unitB] at h; nlinarith only [h]
  rw [←pairing_sq,←pairing_sq,←lift_pair,←lift_pair,pa,qb,scaleB,scaleR,mirror_metric n hn,
    mul_pow,mul_pow,sq p a pa,sq q b qb,one_mul,one_mul]

/-- Ambient isometry swapping two prescribed points and fixing every point
at equal distance from them. Used to align finite frames. -/
theorem bisector_motion (p q : Point) : ∃ g : Motion, g.toEquiv p=q ∧
    ∀ z, pairing z p=pairing z q → g.toEquiv z=z := by
  by_cases equal : p=q
  · exact ⟨Motion.id,equal,fun _ _=>rfl⟩
  let n:=unitLift p-unitLift q
  have a : Bₗ (unitLift p) n=1-pairing p q := by rw [show n=_ from rfl,subR,unitB,lift_pair]
  have norm : Bₗ n n=2*(1-pairing p q) := by
    change Bₗ (unitLift p-unitLift q) (unitLift p-unitLift q)=_
    rw [subB,subR,subR,unitB,unitB,lift_pair,lift_pair,pair_sym q p]; ring
  have ne : Bₗ n n≠0 := by
    intro zero
    have abs : Bₗ (unitLift p) n=0 := by linarith only [a,norm,zero]
    have same:=null_tangent p ((symmB _ _).trans abs) zero
    exact equal (inject_lift (sub_eq_zero.mp same))
  let g : Motion := ⟨⟨flipPoint n ne,flipPoint n ne,flip_twice n ne,flip_twice n ne⟩,flip_metric n ne⟩
  refine ⟨g,?_,?_⟩
  · have coeff : 2*Bₗ (unitLift p) n/Bₗ n n=1 := (div_eq_iff ne).mpr (by rw [a,norm,one_mul])
    have eq : mirror n (unitLift p)=unitLift q := by rw [mirror,coeff,one_smul]; dsimp [n]; abel
    exact (project_multiple ((mirror_metric n ne (unitLift p) _).trans (unitB p)) _ one_ne_zero (eq.trans (one_smul ℝ _).symm)).trans (materialize_lift q)
  · intro z h
    have eq : Bₗ (unitLift z) n=0 := by change Bₗ _ (_-_)=_; rw [subR,lift_pair,lift_pair,h,sub_self]
    have fix : mirror n (unitLift z)=unitLift z := by simp [mirror,eq]
    exact (project_multiple ((mirror_metric n ne (unitLift z) _).trans (unitB z)) _ one_ne_zero (fix.trans (one_smul ℝ _).symm)).trans (materialize_lift z)

/-- Any two finite, pointwise labelled configurations with equal complete
distance matrices are related by a single physical Klein isometry. -/
theorem finite_congruence {I : Type*} [Fintype I] (a b : I→Point)
    (gram : ∀ i j, pairing (a i) (a j)=pairing (b i) (b j)) :
    ∃ g : Motion, ∀ i,g.toEquiv (a i)=b i := by
  classical
  suffices H : ∀ s : Finset I, ∃ g : Motion, ∀ i∈s,g.toEquiv (a i)=b i by
    obtain ⟨g,hg⟩:=H Finset.univ; exact ⟨g,fun i=>hg i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Motion.id,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨g,hg⟩:=ih
    obtain ⟨h,hi,fix⟩:=bisector_motion (g.toEquiv (a i)) (b i)
    refine ⟨g.then h,?_⟩
    intro j hj; change h.toEquiv (g.toEquiv (a j))=b j
    rcases Finset.mem_insert.mp hj with rfl|mem
    · exact hi
    · rw [←hg j mem]; apply fix
      rw [pairing_motion,gram,hg j mem]

#print axioms bisector_motion
#print axioms finite_congruence
end
end FreeInventory.Variable.Polygon
