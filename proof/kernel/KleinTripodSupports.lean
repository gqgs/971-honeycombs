import KleinRadialCones
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace FreeInventory.Klein
open Census Census.Geometry Set
noncomputable section

def nextSite (k : Kind) (a : Z3) (i : Fin 3) : Z3 := ((sites k).filter (edge k a)).getD i.val 0

private def cross (a b : Z3) : Z3 := (a.2.1*b.2.2-a.2.2*b.2.1,
  a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)

def normal (k : Kind) (a : Z3) (i : Fin 3) : Z3 :=
  let n := cross (nextSite k a (i+1)-a) (nextSite k a (i+2)-a)
  if ip n (nextSite k a i) < ip n a then n else -n

private def supportCheck (k : Kind) (a : Z3) (i : Fin 3) : Bool :=
  let n := normal k a i
  (sites k).all (fun b => decide (ip n b ≤ ip n a)) &&
  (List.finRange 3).all (fun j => decide (nextSite k a j∈sites k ∧ edge k a (nextSite k a j)=true ∧
    (if i=j then ip n (nextSite k a j) < ip n a else ip n (nextSite k a j)=ip n a)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem supports (k : Kind) :
    (sites k).all (fun a => (List.finRange 3).all (supportCheck k a))=true := by
  cases k <;> decide +kernel

private theorem checked {k : Kind} {a : Z3} (ha : a∈sites k) (i : Fin 3) :
    supportCheck k a i=true := List.all_eq_true.mp (List.all_eq_true.mp (supports k) a ha) i (by simp)

theorem next_mem {k : Kind} {a : Z3} (ha : a∈sites k) (i : Fin 3) :
    nextSite k a i∈sites k ∧ edge k a (nextSite k a i)=true := by
  have h := checked ha i
  simp only [supportCheck,Bool.and_eq_true] at h
  have j := of_decide_eq_true (List.all_eq_true.mp h.2 i (by simp))
  exact ⟨j.1,j.2.1⟩

private def zvec (n : Z3) : V := ⟨n.1,n.2.1,n.2.2⟩
private theorem dot_coord (k : Kind) (n a : Z3) :
    (zvec n).dot (coord k a)=(ip n a:ℝ)/denom k := by
  unfold zvec V.dot coord ip
  push_cast; ring

def endpoint (g : Motion) {k : Kind} {a : Z3} (ha : a∈sites k) (i : Fin 3) : Point :=
  g.toEquiv (placedSite k (nextSite k a i) (next_mem ha i).1)

private def lin (m : V) : Triple →ₗ[ℝ] ℝ where
  toFun x := m.dot (vec x)
  map_add' x y := by dsimp [vec,V.dot]; ring
  map_smul' x y := by dsimp [vec,V.dot]; ring

/-- Every placed trivalent corner has three genuine supporting planes,
strict on exactly one of its three metric edge directions. -/
theorem placed_support (g : Motion) {k : Kind} {a : Z3} (ha : a∈sites k) (i : Fin 3) :
    let o := g.toEquiv (placedSite k a ha)
    let dir := fun j => flat (endpoint g ha j)-flat o
    ∃ l : Triple →ₗ[ℝ] ℝ, (∀ v∈radial o (g.toEquiv '' solid k), 0≤l v) ∧
      0<l (dir i) ∧ ∀ j, j≠i → l (dir j)=0 := by
  let n := normal k a i
  have h := checked ha i
  simp only [supportCheck,Bool.and_eq_true] at h
  have h₁ (b) (hb : b∈sites k) : ip n b ≤ ip n a := of_decide_eq_true (List.all_eq_true.mp h.1 b hb)
  have h₂ (j : Fin 3) := (of_decide_eq_true (List.all_eq_true.mp h.2 j (by simp))).2.2
  let x := placedSite k a ha
  have DP := denomPositive k
  have bound (y : Point) (hy : seed k y) : (zvec n).dot y.val ≤ (zvec n).dot x.val := by
    obtain ⟨b,hb,eq⟩ := hy
    change _ ≤ (zvec n).dot (coord k a)
    rw [eq,dot_coord,dot_coord]
    apply (div_le_div_iff_of_pos_right DP).2
    exact_mod_cast h₁ b hb
  obtain ⟨m,B,weak,on⟩ := MetricHalfspace.affine_transport g (zvec n) x
  have root : m.dot (g.toEquiv x).val=B := (on x).mp rfl
  have val (j : Fin 3) : m.dot (endpoint g ha j).val ≤B := (weak _).mp (bound _ ⟨_,(next_mem ha j).1,rfl⟩)
  have less : m.dot (endpoint g ha i).val<B := by
    apply lt_of_le_of_ne (val i)
    intro eq
    have bad := (on _).mpr eq
    change (zvec n).dot (coord k (nextSite k a i))=(zvec n).dot (coord k a) at bad
    rw [dot_coord,dot_coord,div_left_inj' DP.ne'] at bad
    have z : ip n (nextSite k a i)=ip n a := by exact_mod_cast bad
    exact (show ip n (nextSite k a i) < ip n a by simpa [n] using h₂ i).ne z
  have equal (j : Fin 3) (hj : j≠i) : m.dot (endpoint g ha j).val=B := by
    apply (on _).mp
    change (zvec n).dot (coord k (nextSite k a j))=(zvec n).dot (coord k a)
    rw [dot_coord,dot_coord,div_left_inj' DP.ne']
    exact_mod_cast (show ip n (nextSite k a j)=ip n a by simpa [n,Ne.symm hj] using h₂ j)
  dsimp only
  refine ⟨-lin m,?_,?_,?_⟩
  · rintro v ⟨t,tp,z,⟨s,sm,rfl⟩,eq⟩
    have w : lin m (flat (g.toEquiv s))≤B := (weak s).mp (sm _ _ bound)
    have root' : lin m (flat (g.toEquiv (placedSite k a ha)))=B := root
    rw [eq,map_add,map_smul,root'] at w
    change B+t*lin m v≤B at w
    change 0≤ -(lin m v); by_contra! bad; linarith only [w,mul_pos tp (by linarith : 0<lin m v)]
  · change 0< -(lin m (flat (endpoint g ha i)-flat (g.toEquiv x)))
    rw [map_sub]; change 0< -(m.dot (endpoint g ha i).val - m.dot (g.toEquiv x).val)
    linarith only [less,root]
  · intro j hj
    change -(lin m (flat (endpoint g ha j)-flat (g.toEquiv x)))=0
    rw [map_sub]; change -(m.dot (endpoint g ha j).val - m.dot (g.toEquiv x).val)=0
    rw [equal j hj,root,sub_self,neg_zero]

#print axioms next_mem
#print axioms placed_support
end
end FreeInventory.Klein
