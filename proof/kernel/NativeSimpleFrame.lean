import NativeJunctionRank
import NativeRankThreeCertificate

/-! A simple frame of genuine physical roots at each full-dimensional
block, using the certified rank-three integer alternatives. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
open SquareHex.RootCodes
noncomputable section
variable {I : Type*} [Finite I] (C : CellData I)

def cart (a b : R4) := (1-C.edgeCosh)⁻¹ * lor a b
omit [Finite I] in
theorem cart_comm (a b : R4) : cart C a b=cart C b a := by unfold cart; rw [lor_comm]
omit [Finite I] in
theorem cart_add₁ (a b z : R4) : cart C (a+b) z=cart C a z+cart C b z := by
  unfold cart; rw [lor_add_left,mul_add]
omit [Finite I] in
theorem cart_add₂ (a b z : R4) : cart C z (a+b)=cart C z a+cart C z b := by
  unfold cart; rw [map_add,mul_add]
omit [Finite I] in
theorem cart_smul₁ (t : ℝ) (x y : R4) : cart C (t • x) y=t*cart C x y := by
  unfold cart; rw [lor_smul_left]; ring
omit [Finite I] in
theorem cart_smul₂ (t : ℝ) (x y : R4) : cart C x (t • y)=t*cart C x y := by
  unfold cart; rw [map_smul,smul_eq_mul]; ring

omit [Finite I] in
theorem edge_gap {p : Point} {x : R4} (h : x∈rootsAt C p) : 1-C.edgeCosh≠0 := by
  obtain ⟨⟨w,_⟩,_⟩ := h
  linarith only [(normal_norm C w).2]
omit [Finite I] in
theorem cart_self {p : Point} {a : R4} (h : a∈rootsAt C p) : cart C a a=2 := by
  rw [cart,direction_norm C h.1]
  field_simp [edge_gap C h]
theorem cart_string {p : Point} (inside : flat p∈nativeBody C) {a b : R4}
    (ha : a∈rootsAt C p) (hb : b∈rootsAt C p) :
    ∃ k : ℤ, -2≤k ∧ k≤2 ∧ cart C a b=k ∧ b-(k:ℝ) • a∈rootsAt C p := by
  obtain ⟨k,lo,hi,e,r⟩ := native_root_string C inside ha hb
  refine ⟨k,lo,hi,?_,r⟩
  rw [direction_norm C ha.1] at e
  unfold cart
  field_simp [edge_gap C ha]
  linarith only [e]

omit [Finite I] in
theorem root_neg {p : Point} {a : R4} (h : a∈rootsAt C p) : -a∈rootsAt C p :=
  ⟨direction_neg C h.1,by rw [lor_neg_left,h.2,neg_zero]⟩

def put (r : Fin 3 → R4) (z : RootCodes.Z3) : R4 := (z.1:ℝ) • r 0+(z.2.1:ℝ) • r 1+(z.2.2:ℝ) • r 2
def dataGram (r : Fin 3 → R4) : ℝ × ℝ × ℝ := (cart C (r 0) (r 1),cart C (r 0) (r 2),cart C (r 1) (r 2))
def cast3 (z : RootCodes.Z3) : ℝ × ℝ × ℝ := (z.1,z.2.1,z.2.2)

omit [Finite I] in
theorem cart_put {p : Point} {r : Fin 3 → R4} (roots : ∀ i, r i∈rootsAt C p)
    {g : RootCodes.Z3} (gram : dataGram C r=cast3 g) (x y : RootCodes.Z3) :
    cart C (put r x) (put r y)=(RootCodes.ip g x y:ℝ) := by
  obtain ⟨g₁,g₂,g₃⟩ := Prod.mk.inj gram |>.imp_right Prod.mk.inj
  have rev {i j : Fin 3} {c : ℝ} (h : cart C (r i) (r j)=c) :
      cart C (r j) (r i)=c := (cart_comm C _ _).trans h
  simp only [put,cart_smul₁,cart_smul₂,cart_add₁,cart_add₂,cart_self C (roots _),g₁,g₂,g₃,rev g₁,rev g₂,rev g₃]
  simp [RootCodes.ip,RootCodes.dot,mat]; ring

private theorem put_neg (r : Fin 3 → R4) (x : RootCodes.Z3) : put r (-x)= -put r x := by
  simp [put,neg_smul]; abel
theorem put_refl (r : Fin 3 → R4) (g x y : RootCodes.Z3) :
    put r (RootCodes.refl g x y)=put r y-(RootCodes.ip g x y:ℝ) • put r x := by
  simp [put,RootCodes.refl,Int.cast_sub,Int.cast_mul,smul_add,sub_smul,smul_smul]; module

theorem move_root {p : Point} (inside : flat p∈nativeBody C) {r : Fin 3 → R4}
    (rs : ∀ i, r i∈rootsAt C p) {g : RootCodes.Z3} (gram : dataGram C r=cast3 g) (x : RootCodes.Z3)
    (mem : x∈moves g) : put r x∈rootsAt C p := by
  have first {v : RootCodes.Z3} (m : v∈RootCodes.basis) : put r v∈rootsAt C p := by
    rcases (show v=(1,0,0) ∨ v=(0,1,0) ∨ v=(0,0,1) by simpa [RootCodes.basis] using m) with rfl|rfl|rfl
    · simpa [put] using rs 0
    · simpa [put] using rs 1
    · simpa [put] using rs 2
  have pos {v : RootCodes.Z3} (m : v∈RootCodes.basis ++ RootCodes.basis.flatMap fun a => RootCodes.basis.map (RootCodes.refl g a)) :
      put r v∈rootsAt C p := by
    rcases List.mem_append.mp m with h|h
    · exact first h
    · obtain ⟨a,ha,hit⟩ := List.mem_flatMap.mp h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
      obtain ⟨k,_,_,eq,reflected⟩ := cart_string C inside (first ha) (first hb)
      rw [put_refl,←cart_put C rs gram,eq]; exact reflected
  rcases List.mem_append.mp mem with h|h
  · exact pos h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    rw [put_neg]; exact root_neg C (pos hv)

private theorem put_zero {r : Fin 3 → R4} (li : LinearIndependent ℝ r) {x : RootCodes.Z3} (h : put r x=0) : x=0 := by
  let c : Fin 3 → ℝ := ![(x.1:ℝ),(x.2.1:ℝ),(x.2.2:ℝ)]
  have z := Fintype.linearIndependent_iff.mp li c (by simpa [c,put,Fin.sum_univ_three,add_assoc] using h)
  obtain ⟨a,b,d⟩ := x
  have x0 : (a:ℝ)=0 := z 0
  have x1 : (b:ℝ)=0 := z 1
  have x2 : (d:ℝ)=0 := z 2
  simp [show a=0 by exact_mod_cast x0,show b=0 by exact_mod_cast x1,show d=0 by exact_mod_cast x2]

/-- Every full recovered block has a frame of actual tangent roots with
exactly the normalized Gram of A1³, A2×A1 or A3. -/
theorem full_simple_frame {a p : Point} (base : Vertex C a) (inside : flat p∈nativeBody C)
    (full : (interior (dualBlock (physicalSites C a) p)).Nonempty) :
    ∃ k : Shape, ∃ r : Fin 3 → R4, (∀ i, r i∈rootsAt C p) ∧ dataGram C r=cast3 (RootCodes.gram k) := by
  obtain ⟨r,rs,li,_⟩ := full_root_basis C base inside full
  obtain ⟨u,ul,uh,uval,_⟩ := cart_string C inside (rs 0) (rs 1)
  obtain ⟨v,vl,vh,vval,_⟩ := cart_string C inside (rs 0) (rs 2)
  obtain ⟨w,wl,wh,wval,_⟩ := cart_string C inside (rs 1) (rs 2)
  let g : RootCodes.Z3 := (u,v,w)
  have gramR : dataGram C r=cast3 g := Prod.ext uval (Prod.ext vval wval)
  have ok := of_bounds (g:=g) ⟨ul,uh,vl,vh,wl,wh⟩
  cases e : witness g with
  | null x =>
    rw [e] at ok
    obtain ⟨nonzero,zero⟩ := of_decide_eq_true ok
    have n := cart_put C rs gramR x x
    rw [zero,Int.cast_zero,cart,mul_eq_zero] at n
    have ort : lor (put r x) (unitLift p)=0 := by
      simp only [put,lor_add_left,lor_smul_left,(rs _).2,mul_zero,add_zero]
    exact (nonzero (put_zero li (null_tangent p ort (n.resolve_left (inv_ne_zero (edge_gap C (rs 0))))))).elim
  | frame k x y z =>
    rw [e] at ok
    obtain ⟨hx,hy,hz,hg⟩ := of_decide_eq_true ok
    let R : Fin 3 → R4 := ![put r x,put r y,put r z]
    refine ⟨k,R,?_,?_⟩
    · intro i; fin_cases i
      · exact move_root C inside rs gramR x hx
      · exact move_root C inside rs gramR y hy
      · exact move_root C inside rs gramR z hz
    · change (cart C (put r x) (put r y),cart C (put r x) (put r z),cart C (put r y) (put r z))=_
      simp only [cart_put C rs gramR]
      exact congrArg cast3 hg

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.cart_string
#print axioms SquareHex.NativeSites.full_simple_frame
