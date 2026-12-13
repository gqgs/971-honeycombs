import CyclicPolygonGeometry

namespace FreeInventory.Variable.Polygon
open Census Census.Geometry Census.Geometry.Orientation Census.Projective FreeInventory.Klein Real Set
noncomputable section

def order : FaceLabel → Nat | .tri=>3 | .quad=>4 | .hex=>6
private theorem sides_eq (f : FaceLabel) : sides f=(order f:ℝ) := by cases f <;> rfl

namespace CyclicPolygon
variable {f : FaceLabel} (P : CyclicPolygon f)

def point (i : Fin (order f)) := P.vertex i.val
def vertices := Set.range P.point
def body := hull P.vertices

theorem vertex_in_body (i : ℤ) : P.vertex i∈P.body := by
  let n : ℤ:=order f
  have np : 0<n := by cases f <;> norm_num [n,order]
  have per : Function.Periodic P.vertex n := by intro z; have h:=P.period z; cases f <;> exact h
  have lo:=Int.emod_nonneg i np.ne'
  have hi:=Int.emod_lt_of_pos i np
  let j : Fin (order f) := ⟨(i%n).toNat,by change (i%n).toNat<(order f); omega⟩
  have eq : P.point j=P.vertex i := by
    change P.vertex (((i%n).toNat:ℤ))=P.vertex i
    rw [Int.toNat_of_nonneg lo]
    exact ((per.int_mul (i/n)) (i%n)).symm.trans (congrArg P.vertex (Int.emod_add_ediv_mul i n))
  intro L test
  exact test _ ⟨j,eq⟩

private theorem different {i j : Fin (order f)} (ne : i≠j) : 1<pairing (P.point i) (P.point j) := by
  have D : 0<(order f:ℝ) := by cases f <;> norm_num [order]
  have il : (i.val:ℝ)<order f := by exact_mod_cast i.isLt
  have jl : (j.val:ℝ)<order f := by exact_mod_cast j.isLt
  have dn : (j.val:ℝ)-(i.val:ℝ)≠0 := by
    intro eq; apply ne; apply Fin.ext; exact_mod_cast (sub_eq_zero.mp eq).symm
  have ip : 0≤(i.val:ℝ) := by positivity
  have jp : 0≤(j.val:ℝ) := by positivity
  let t:=2*π*((j.val:ℝ)-i.val)/(order f:ℝ)
  have lim : -(2*π)<t ∧ t<2*π := by
    constructor
    · apply (lt_div_iff₀ D).mpr
      nlinarith only [mul_pos Real.two_pi_pos (show 0<(j.val:ℝ)-i.val+order f by linarith only [il,jp])]
    · apply (div_lt_iff₀ D).mpr
      nlinarith only [mul_pos Real.two_pi_pos (show 0<(order f:ℝ)-((j.val:ℝ)-i.val) by linarith only [jl,ip])]
  have nn : t≠0:=div_ne_zero (mul_ne_zero Real.two_pi_pos.ne' dn) D.ne'
  have hit : cos t<1 := lt_of_le_of_ne (Real.cos_le_one t) (fun eq=>
    nn ((Real.cos_eq_one_iff_of_lt_of_lt lim.1 lim.2).mp eq))
  rw [point,point,P.chord]
  push_cast
  rw [sides_eq]
  change 1<P.radial^2-(P.radial^2-1)*cos t
  have r:=P.nontrivial
  nlinarith only [mul_pos (show 0<P.radial^2-1 by nlinarith) (sub_pos.mpr hit)]

theorem point_injective : Function.Injective P.point := by
  intro i j eq
  by_contra ne
  have h:=P.different ne; rw [eq,pair_self] at h; exact lt_irrefl _ h

private def liftForm (p : Point) : R4 := fun j => (weight j:ℝ)*hom p.val j/radius p
private theorem lift_eval (p y : Point) :
    linear (liftForm p) (hom y.val)=radius y*pairing p y := by
  have h : linear (liftForm p) (hom y.val)=Projective.form (hom p.val) (hom y.val)/radius p := by
    simp only [linear,liftForm,Projective.form,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h,Projective.form_hom,pairing]; field_simp [(radius_pos p).ne',(radius_pos y).ne']

private def support (i : Fin (order f)) : R4 := fun j =>
  liftForm P.center j/P.radial-liftForm (P.point i) j

private theorem support_val (i : Fin (order f)) (p : Point) :
    linear (P.support i) (hom p.val)=radius p*(pairing P.center p/P.radial-pairing (P.point i) p) := by
  have h : linear (P.support i) (hom p.val)=linear (liftForm P.center) (hom p.val)/P.radial-
      linear (liftForm (P.point i)) (hom p.val) := by
    simp only [linear,support,sub_mul,Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
    congr 1; apply Finset.sum_congr rfl; intro j _; ring
  rw [h,lift_eval,lift_eval]; ring

private theorem support_seed (i j : Fin (order f)) :
    linear (P.support i) (hom (P.point j).val)≤0 ∧
      (linear (P.support i) (hom (P.point j).val)=0 → j=i) := by
  have r:=P.nontrivial
  rw [P.support_val,show pairing P.center (P.point j)=P.radial from P.circum _,div_self (by linarith)]
  by_cases eq : i=j
  · subst j; simp [pair_self]
  · have neg:=mul_neg_of_pos_of_neg (radius_pos (P.point j)) (sub_neg.mpr (P.different eq))
    exact ⟨neg.le,fun zero => (neg.ne zero).elim⟩

private theorem hull_unique {S : Cell} {p y : Point} (hy : y∈hull S)
    (only : ∀ z∈S,z=p) : y=p := by
  let n:=difference y.val p.val
  let l:=four n.x n.y n.z (-n.dot p.val)
  have val (z : Point) : linear l (hom z.val)=n.dot z.val-n.dot p.val := by
    simp [l,affineLinear,four,V.dot]; ring
  have bound:=hy l (fun z hz=>by rw [only z hz,val,sub_self])
  rw [val] at bound
  change (difference y.val p.val).dot y.val-(difference y.val p.val).dot p.val≤0 at bound
  dsimp [difference,V.dot] at bound
  apply flat_inj
  change (y.val.x,y.val.y,y.val.z)=(p.val.x,p.val.y,p.val.z)
  apply Prod.ext <;> first | apply Prod.ext | skip
  all_goals dsimp <;> nlinarith [sq_nonneg (y.val.x-p.val.x),sq_nonneg (y.val.y-p.val.y),sq_nonneg (y.val.z-p.val.z)]

theorem peak_point (i : Fin (order f)) : Peak P.body (P.point i) := by
  let a:=P.support i
  have supp (z : Point) (hz : z∈P.vertices) : linear a (hom z.val)≤0 := by
    obtain ⟨j,rfl⟩:=hz; exact (P.support_seed i j).1
  have active : linear a (hom (P.point i).val)=0 := by
    rw [show a=P.support i from rfl,P.support_val,pair_self,show pairing P.center (P.point i)=P.radial from P.circum _,
      div_self (show P.radial≠0 by linarith [P.nontrivial]),sub_self,mul_zero]
  refine ⟨fun l test => test _ ⟨i,rfl⟩,⟨a 0,a 1,a 2⟩,?_⟩
  intro y hy ne
  have upper:=hy a supp
  have strict : linear a (hom y.val)<0 := lt_of_le_of_ne upper (by
    intro eq; apply ne
    apply hull_unique (SiteSolids.exposed_vertices P.vertices (Set.finite_range P.point) a supp hy eq)
    rintro z ⟨⟨j,rfl⟩,zj⟩; rw [(P.support_seed i j).2 zj])
  rw [affineLinear] at strict active; linarith

theorem peaks {p : Point} : Peak P.body p ↔ p∈P.vertices := by
  constructor
  · rintro ⟨mem,n,strict⟩
    have ne : P.vertices.Nonempty := by
      have h : 0<order f := by cases f <;> decide
      exact ⟨_,⟨⟨0,h⟩,rfl⟩⟩
    obtain ⟨y,hy,top⟩:=Set.exists_max_image _ (fun y : Point => n.dot y.val) (Set.finite_range P.point) ne
    let l:=four n.x n.y n.z (-n.dot y.val)
    have val (z : Point) : linear l (hom z.val)=n.dot z.val-n.dot y.val := by
      simp [l,affineLinear,four,V.dot]; ring
    have upper:=mem l (fun z hz=>(val z) ▸ sub_nonpos.mpr (top z hz))
    rw [val,sub_nonpos] at upper
    by_contra out
    exact (strict y (fun key test=>test y hy) (fun eq=>out (eq ▸ hy))).not_ge upper
  · rintro ⟨i,rfl⟩; exact P.peak_point i

theorem number_of_peaks : Nat.card {p : Point // Peak P.body p}=order f := by
  let e : Fin (order f) ≃ {p : Point // Peak P.body p} :=
    Equiv.ofBijective (fun i=>⟨P.point i,P.peak_point i⟩) ⟨fun _ _ h=>P.point_injective (congrArg Subtype.val h),
      fun p => by obtain ⟨i,hi⟩:=P.peaks.mp p.property; exact ⟨i,Subtype.ext hi⟩⟩
  exact (Nat.card_congr e).symm.trans (Nat.card_fin _)

#print axioms peaks
#print axioms number_of_peaks
end CyclicPolygon
end
end FreeInventory.Variable.Polygon
