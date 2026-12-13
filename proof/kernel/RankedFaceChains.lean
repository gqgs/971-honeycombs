import NativeBlockBoundaryFaces
import Mathlib.Analysis.Convex.Combination

/-! Positive barycentric supports of ranked chains of convex faces. All
calculations are affine. The center of each face must avoid its proper faces. -/
namespace SquareHex.NativeSites.Chains
open Set Census Census.Geometry FreeInventory.Variable.Polygon
noncomputable section

theorem positive_member {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι→ℝ) (v : ι→Triple)
    {A F : Set Triple} (face : IsExtreme ℝ A F) (conv : Convex ℝ A)
    (weights : ∀ i∈S,0<w i) (inside : ∀ i∈S,v i∈A) (hit : S.centerMass w v∈F)
    {i : ι} (hi : i∈S) : v i∈F := by
  let T := S.erase i
  have decomp : insert i T=S := Finset.insert_erase hi
  by_cases emp : T=∅
  · have one : S={i} := by rw [←decomp,emp]; rfl
    simpa only [one,Finset.centerMass_singleton i v (weights i hi).ne'] using hit
  have th : ∀ j∈T,j∈S := fun j h=>Finset.mem_of_mem_erase h
  have pos : 0<∑ j∈T,w j := Finset.sum_pos (fun j hj=>weights _ (th j hj)) (Finset.nonempty_iff_ne_empty.mpr emp)
  have qi := weights i hi
  have total := add_pos qi pos
  have tm : T.centerMass w v∈A := conv.centerMass_mem (fun j hj=>(weights _ (th j hj)).le) pos
    (fun j hj=>inside _ (th j hj))
  have seg : S.centerMass w v∈openSegment ℝ (v i) (T.centerMass w v) := by
    rw [←decomp,Finset.centerMass_insert i T v (by simp [T]) pos.ne']
    exact ⟨_,_,div_pos qi total,div_pos pos total,by field_simp,rfl⟩
  exact face.left_mem_of_mem_openSegment (inside i hi) tm hit seg

structure Chain (n : ℕ) where
  carrier : Fin n→Set Triple
  corner : Fin n→Triple
  nested : Monotone carrier
  convex : ∀ i,Convex ℝ (carrier i)
  inside : ∀ i,corner i∈carrier i
  center : ∀ i F,Convex ℝ F → IsExtreme ℝ (carrier i) F → corner i∈F → carrier i⊆F

private theorem top (C : Chain n) (w : Fin n→ℝ) (nonneg : ∀ i,0≤w i) (live : ∃ i,0<w i) :
    ∃ i,0<w i ∧ Finset.univ.centerMass w C.corner∈C.carrier i ∧
      ∀ F,Convex ℝ F → IsExtreme ℝ (C.carrier i) F → Finset.univ.centerMass w C.corner∈F → C.carrier i⊆F := by
  classical
  let S := Finset.univ.filter (fun j=>w j≠0)
  obtain ⟨h,wh⟩ := live
  have nz : S.Nonempty := ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,wh.ne'⟩⟩
  let i := S.max' nz
  have hi : i∈S := S.max'_mem nz
  have pos (j) (hj : j∈S) : 0<w j := (nonneg j).lt_of_ne (Finset.mem_filter.mp hj).2.symm
  have inc (j) (hj : j∈S) : C.corner j∈C.carrier i := C.nested (S.le_max' _ hj) (C.inside _)
  have eq : S.centerMass w C.corner=Finset.univ.centerMass w C.corner := Finset.centerMass_filter_ne_zero ..
  refine ⟨i,pos i hi,eq ▸ (C.convex i).centerMass_mem (fun j hj=>(pos j hj).le) (Finset.sum_pos pos nz) inc,?_⟩
  intro F cv f hit
  exact C.center i F cv f (positive_member S w C.corner f (C.convex i) pos inc (eq.symm ▸ hit) hi)

/-- Equality of nonzero positive means forces equality of the largest
positively used faces in the two flags. -/
theorem equal_top (C D : Chain n)
    (left : ∀ i j,IsExtreme ℝ (C.carrier i) (C.carrier i∩D.carrier j))
    (right : ∀ i j,IsExtreme ℝ (D.carrier j) (C.carrier i∩D.carrier j))
    (u v : Fin n→ℝ) (up : ∀ i,0≤u i) (vp : ∀ i,0≤v i)
    (un : ∃ i,0<u i) (vn : ∃ j,0<v j)
    (eq : Finset.univ.centerMass u C.corner=Finset.univ.centerMass v D.corner) :
    ∃ i j,0<u i ∧ 0<v j ∧ C.carrier i=D.carrier j := by
  obtain ⟨i,ui,mem,ltop⟩ := top C u up un
  obtain ⟨j,vj,hit,rtop⟩ := top D v vp vn
  have x := ltop _ ((C.convex i).inter (D.convex j)) (left i j) ⟨mem,eq.symm ▸ hit⟩
  have y := rtop _ ((C.convex i).inter (D.convex j)) (right i j) ⟨eq ▸ mem,hit⟩
  exact ⟨i,j,ui,vj,Subset.antisymm (x.trans inter_subset_right) (y.trans inter_subset_left)⟩

private theorem weights_of_hull (v : Fin n→Triple) {x : Triple} (h : x∈convexHull ℝ (range v)) :
    ∃ w : Fin n→ℝ,(∀ i,0≤w i) ∧ ∑ i,w i=1 ∧ ∑ i,w i • v i=x := by
  classical
  obtain ⟨s,u,pos,one,eq⟩ := (convexHull_range_eq_exists_affineCombination (R:=ℝ) v) ▸ h
  let w (i : Fin n) := if i∈s then u i else 0
  have mass : ∑ i,w i=∑ i∈s,u i := by simp [w]
  have value : ∑ i,w i • v i=∑ i∈s,u i • v i := by simp [w,ite_smul]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ one] at eq
  exact ⟨w,fun i=>by by_cases hi : i∈s; simpa [w,hi] using pos i hi; simp [w,hi],mass.trans one,value.trans eq⟩

/-- Subtract the common barycentric mass once at every matching rank.
A nonzero residual would have equal top faces, hence a common positive
corner, which contradicts the subtraction of the minimum at that corner. -/
theorem common_corners (C D : Chain n)
    (left : ∀ i j,IsExtreme ℝ (C.carrier i) (C.carrier i∩D.carrier j))
    (right : ∀ i j,IsExtreme ℝ (D.carrier j) (C.carrier i∩D.carrier j))
    (identify : ∀ i j,C.carrier i=D.carrier j → i=j ∧ C.corner i=D.corner j) :
    convexHull ℝ (range C.corner) ∩ convexHull ℝ (range D.corner) =
      convexHull ℝ {p | ∃ i,C.corner i=D.corner i ∧ C.corner i=p} := by
  classical
  apply Subset.antisymm _ (subset_inter (convexHull_mono (by rintro _ ⟨i,_,rfl⟩; exact mem_range_self i))
    (convexHull_mono (by rintro _ ⟨i,e,rfl⟩; exact ⟨i,e.symm⟩)))
  rintro p ⟨hc,hd⟩
  obtain ⟨u,up,us,uc⟩ := weights_of_hull C.corner hc
  obtain ⟨v,vp,vs,vc⟩ := weights_of_hull D.corner hd
  let m (i : Fin n) := if C.corner i=D.corner i then min (u i) (v i) else 0
  let a (i : Fin n) := u i-m i
  let b (i : Fin n) := v i-m i
  have ap (i) : 0≤a i := sub_nonneg.mpr (by unfold m; split <;> first | exact min_le_left .. | exact up i)
  have bp (i) : 0≤b i := sub_nonneg.mpr (by unfold m; split <;> first | exact min_le_right .. | exact vp i)
  have sm : ∑ i,a i=∑ i,b i := by simp only [a,b,Finset.sum_sub_distrib,us,vs]
  have removed : ∑ i,m i • C.corner i=∑ i,m i • D.corner i := by
    apply Finset.sum_congr rfl; intro i _; by_cases e : C.corner i=D.corner i <;> simp [m,e]
  have cm : Finset.univ.centerMass a C.corner=Finset.univ.centerMass b D.corner := by
    simp only [Finset.centerMass,sm,a,b,sub_smul,Finset.sum_sub_distrib,uc,vc,removed]
  have zero (i) : a i=0 := by
    by_contra ne
    have ai := (ap i).lt_of_ne (Ne.symm ne)
    have live : ∃ j,0<b j := by
      by_contra! neg
      have z : ∀ j,b j=0 := fun j=>le_antisymm (neg j) (bp j)
      have mass := Finset.sum_pos' (fun j _=>ap j) ⟨i,Finset.mem_univ _,ai⟩
      simp [sm,z] at mass
    obtain ⟨j,k,aj,bk,id⟩ := equal_top C D left right a b ap bp ⟨i,ai⟩ live cm
    obtain ⟨rfl,corner⟩ := identify j k id
    rcases le_total (u j) (v j) with low|low
    · simp [a,m,corner,min_eq_left low] at aj
    · simp [b,m,corner,min_eq_right low] at bk
  let S := Finset.univ.filter (fun i=>C.corner i=D.corner i)
  have off (i) (hi : i∉S) : u i=0 := by
    have ne : C.corner i≠D.corner i := by simpa [S] using hi
    simpa [a,m,ne] using zero i
  have mass : ∑ i∈S,u i=1 := (Finset.sum_subset (Finset.subset_univ _) (fun i _ h=>off i h)).trans us
  have val : ∑ i∈S,u i • C.corner i=p := (Finset.sum_subset (Finset.subset_univ _) (fun i _ h=>by rw [off i h,zero_smul])).trans uc
  rw [←val]
  apply (convex_convexHull ℝ _).sum_mem (fun i _=>up i) mass
  intro i hi; exact subset_convexHull ℝ _ ⟨i,(Finset.mem_filter.mp hi).2,rfl⟩

end
end SquareHex.NativeSites.Chains
#print axioms SquareHex.NativeSites.Chains.positive_member
#print axioms SquareHex.NativeSites.Chains.equal_top
#print axioms SquareHex.NativeSites.Chains.common_corners
