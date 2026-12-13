import NativeSimpleFrame
import NativeRootLengthCertificate

/-! Exhaustion of the actual mirror system at each full-dimensional
native Delaunay junction in its normalized three-root frame. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
open SquareHex.RootCodes
noncomputable section
variable {I : Type*} [Finite I] (C : CellData I)

def readings (r : Fin 3 → R4) : R4 →ₗ[ℝ] Triple :=
  let f (i : Fin 3) := (1-C.edgeCosh)⁻¹ • lor (r i)
  (f 0).prod ((f 1).prod (f 2))

omit [Finite I] in
theorem readings_put {p : Point} {r : Fin 3 → R4} (rs : ∀ i, r i∈rootsAt C p)
    {g : RootCodes.Z3} (hg : dataGram C r=cast3 g) (x : RootCodes.Z3) :
    readings C r (put r x)=cast3 (mat g x) := by
  have row (a : RootCodes.Z3) := cart_put C rs hg a x
  change (cart C (r 0) (put r x),cart C (r 1) (put r x),cart C (r 2) (put r x))=_
  apply Prod.ext
  · simpa [put,RootCodes.ip,RootCodes.dot] using row (1,0,0)
  · apply Prod.ext
    · simpa [put,RootCodes.ip,RootCodes.dot] using row (0,1,0)
    · simpa [put,RootCodes.ip,RootCodes.dot] using row (0,0,1)

omit [Finite I] in
theorem simple_span {r : Fin 3 → R4} {p : Point} (rs : ∀ i, r i∈rootsAt C p)
    {k : Shape} (hg : dataGram C r=cast3 (RootCodes.gram k)) :
    Submodule.span ℝ (range r)=tangentSpace p := by
  have li : LinearIndependent ℝ r := by
    rw [Fintype.linearIndependent_iff]
    intro t ht j
    obtain ⟨ab,ac,bc⟩ := Prod.mk.inj hg |>.imp_right Prod.mk.inj
    have rev {n m : Fin 3} {c : ℝ} (h : cart C (r n) (r m)=c) : cart C (r m) (r n)=c :=
      (cart_comm C _ _).trans h
    have e (i : Fin 3) : cart C (r i) (t 0 • r 0+t 1 • r 1+t 2 • r 2)=0 := by
      rw [show t 0 • r 0+t 1 • r 1+t 2 • r 2=0 by simpa [Fin.sum_univ_three,add_assoc] using ht]
      simp [cart]
    have e0 := e 0; have e1 := e 1; have e2 := e 2
    simp only [cart_add₂,cart_smul₂,cart_self C (rs _),ab,ac,bc,rev ab,rev ac,rev bc] at e0 e1 e2
    cases k <;> norm_num [RootCodes.gram,cast3] at e0 e1 e2 <;> fin_cases j <;>
      first | change t 0=0; linarith only [e0,e1,e2] | change t 1=0; linarith only [e0,e1,e2] | change t 2=0; linarith only [e0,e1,e2]
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (lor_comm _ _).trans (rs j).2
  · rw [tangent_rank,finrank_span_eq_card li]; decide

omit [Finite I] in
theorem readings_injective {r : Fin 3 → R4} {p : Point} (rs : ∀ i, r i∈rootsAt C p)
    {k : Shape} (hg : dataGram C r=cast3 (RootCodes.gram k)) :
    Set.InjOn (readings C r) (tangentSpace p) := by
  intro x hx y hy same
  let v := x-y
  have vt : v∈tangentSpace p := (tangentSpace p).sub_mem hx hy
  have mem := vt
  rw [←simple_span C rs hg] at mem
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  have read0 : readings C r v=0 := by dsimp [v]; rw [map_sub,same,sub_self]
  obtain ⟨h0,h1,h2⟩ := Prod.mk.inj read0 |>.imp_right Prod.mk.inj
  have van (i : Fin 3) : lor v (r i)=0 := by
    rw [lor_comm]
    apply Or.resolve_left _ (inv_ne_zero (edge_gap C (rs 0)))
    apply mul_eq_zero.mp
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have null : lor v v=0 := by
    conv_lhs => rhs; rw [←hc]
    simp [map_sum,map_smul,van]
  exact sub_eq_zero.mp (null_tangent p ((lor_comm _ _).trans vt) null)

omit [Finite I] in
theorem put_tangent {r : Fin 3 → R4} {p : Point} (rs : ∀ i, r i∈rootsAt C p) (x : RootCodes.Z3) :
    put r x∈tangentSpace p := by
  have inc (i : Fin 3) : r i∈tangentSpace p := (lor_comm _ _).trans (rs i).2
  exact (tangentSpace p).add_mem ((tangentSpace p).add_mem ((tangentSpace p).smul_mem _ (inc 0))
    ((tangentSpace p).smul_mem _ (inc 1))) ((tangentSpace p).smul_mem _ (inc 2))

/-- The whole active signed mirror system is exactly the explicit list.
Both exclusion and existence are proved in each physically obtained frame. -/
theorem roots_exact {p : Point} (inside : flat p∈nativeBody C) {r : Fin 3 → R4}
    (rs : ∀ i, r i∈rootsAt C p) {k : Shape} (hg : dataGram C r=cast3 (RootCodes.gram k)) :
    rootsAt C p=put r '' (↑(signed k).toFinset : Set RootCodes.Z3) := by
  ext d
  constructor
  · intro hd
    obtain ⟨u,ul,uh,ue,_⟩ := cart_string C inside (rs 0) hd
    obtain ⟨v,vl,vh,ve,_⟩ := cart_string C inside (rs 1) hd
    obtain ⟨w,wl,wh,we,_⟩ := cart_string C inside (rs 2) hd
    let b : RootCodes.Z3 := (u,v,w)
    have val : readings C r d=cast3 b := Prod.ext ue (Prod.ext ve we)
    obtain ⟨matrix,finish⟩ := length_receipt k b ⟨ul,uh,vl,vh,wl,wh⟩
    have dt : d∈tangentSpace p := (lor_comm _ _).trans hd.2
    have eq : put r (adj k b)=(den k:ℝ) • d := by
      apply readings_injective C rs hg (put_tangent C rs _) ((tangentSpace p).smul_mem _ dt)
      rw [readings_put C rs hg,matrix,map_smul,val]
      ext <;> simp [cast3]
    have norm := cart_put C rs hg (adj k b) (adj k b)
    rw [eq,cart_smul₁,cart_smul₂,cart_self C hd] at norm
    have n : RootCodes.ip (RootCodes.gram k) (adj k b) (adj k b)=2*(den k)^2 := by
      exact_mod_cast (show (RootCodes.ip _ _ _:ℝ)=2*(den k:ℝ)^2 by linarith only [norm])
    obtain ⟨z,hz,zb⟩ := finish n
    exact ⟨z,by simpa using hz,readings_injective C rs hg (put_tangent C rs _) dt (by rw [readings_put C rs hg,zb,val])⟩
  · rintro ⟨v,hv,rfl⟩
    have mem := in_stage k (show v∈signed k by simpa using hv)
    rcases List.mem_append.mp mem with m|m
    · exact move_root C inside rs hg v m
    · obtain ⟨a,ha,t⟩ := List.mem_flatMap.mp m
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp t
      have ma : a∈moves (RootCodes.gram k) := List.mem_append_left _ (List.mem_append_left _ ha)
      obtain ⟨i,_,_,eq,ref⟩ := cart_string C inside (move_root C inside rs hg _ ma) (move_root C inside rs hg _ hb)
      rw [put_refl,←cart_put C rs hg,eq]; exact ref

theorem full_root_system {a p : Point} (base : Vertex C a) (inside : flat p∈nativeBody C)
    (full : (interior (dualBlock (physicalSites C a) p)).Nonempty) :
    ∃ k : Shape, ∃ r : Fin 3 → R4, dataGram C r=cast3 (RootCodes.gram k) ∧
      Submodule.span ℝ (range r)=tangentSpace p ∧ rootsAt C p=put r '' (↑(signed k).toFinset : Set RootCodes.Z3) := by
  obtain ⟨k,r,rs,hg⟩ := full_simple_frame C base inside full
  exact ⟨k,r,hg,simple_span C rs hg,roots_exact C inside rs hg⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.simple_span
#print axioms SquareHex.NativeSites.roots_exact
#print axioms SquareHex.NativeSites.full_root_system
