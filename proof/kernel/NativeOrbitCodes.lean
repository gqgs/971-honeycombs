import NativeRootLengthCertificate
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The exact orbit vertices of the three root zonotopes. Ranks of four
partial sums preserve every required strict comparison, including when
irrelevant pairs of partial sums are tied. -/
namespace SquareHex.RootCodes
open Finset
abbrev Real3 := ℝ × ℝ × ℝ
def rd (h : Real3) (v : Z3) := h.1*v.1+h.2.1*v.2.1+h.2.2*v.2.2
noncomputable def orbitCode (k : Shape) (h : Real3) : Z3 :=
  ∑ v∈(positives k).toFinset, if 0<rd h v then v else -v
def idot (h v : Z3) := dot h v
def iCode (k : Shape) (h : Z3) : Z3 :=
  ∑ v∈(positives k).toFinset, if 0<idot h v then v else -v
def gaps (q : Fin 4 → Fin 4) : Z3 :=
  (((q 1).val:ℤ)-(q 0).val,((q 2).val:ℤ)-(q 1).val,((q 3).val:ℤ)-(q 2).val)
abbrev Quad := Fin 4 × Fin 4 × Fin 4 × Fin 4
def unpack (q : Quad) : Fin 4 → Fin 4 := ![q.1,q.2.1,q.2.2.1,q.2.2.2]
def rankCodes (k : Shape) : Finset Z3 :=
  ((univ : Finset Quad).filter (fun q => (positives k).all (fun v => decide (idot (gaps (unpack q)) v≠0)))).image
    (fun q => iCode k (gaps (unpack q)))

/-- Standard doubled coordinates in the simple-root basis. For A2 and
A3 the simple roots are consecutive coordinate differences. The list of
prefix sums is the inverse change of coordinates on the sum-zero plane. -/
def modelVertices : Shape → Finset Z3
  | .cube => ((([-1,1] : List ℤ).flatMap (fun x => ([-1,1] : List ℤ).flatMap (fun y =>
      ([-1,1] : List ℤ).map (fun z => (x,y,z)))))).toFinset
  | .prism => ((([-2,0,2] : List ℤ).permutations').flatMap fun q =>
      ([-1,1] : List ℤ).map fun z => (q[0]!, q[0]!+q[1]!, z)).toFinset
  | .trunc => ((([-3,-1,1,3] : List ℤ).permutations').map fun q =>
      (q[0]!,q[0]!+q[1]!,q[0]!+q[1]!+q[2]!)).toFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem codes_checked : (rankCodes .cube=modelVertices .cube ∧ (modelVertices .cube).card=8) ∧
    (rankCodes .prism=modelVertices .prism ∧ (modelVertices .prism).card=12) ∧
    (rankCodes .trunc=modelVertices .trunc ∧ (modelVertices .trunc).card=24) := by decide

theorem model_eq (k : Shape) : rankCodes k=modelVertices k := by
  cases k
  · exact codes_checked.1.1
  · exact codes_checked.2.1.1
  · exact codes_checked.2.2.1

private noncomputable def lower (s : Fin 4 → ℝ) (j : Fin 4) := univ.filter (fun i => s i<s j)
private noncomputable def ranks (s : Fin 4 → ℝ) (j : Fin 4) : Fin 4 :=
  ⟨(lower s j).card,by
    have h : lower s j ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun eq => by
      have m : j∈lower s j := eq ▸ mem_univ j
      exact (lt_irrefl _) (mem_filter.mp m).2⟩
    simpa using card_lt_card h⟩
private theorem ranks_lt (s : Fin 4 → ℝ) (i j : Fin 4) : ranks s i < ranks s j ↔ s i<s j := by
  have mono (a b) (h : s a<s b) : ranks s a<ranks s b := by
    change (lower s a).card<(lower s b).card
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun t ht => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp ht).2 h⟩,?_⟩
    intro eq
    have m : a∈lower s a := eq ▸ mem_filter.mpr ⟨mem_univ _,h⟩
    exact (lt_irrefl _) (mem_filter.mp m).2
  refine ⟨fun h => ?_,mono _ _⟩
  rcases lt_trichotomy (s i) (s j) with a|e|b
  · exact a
  · have same : lower s i=lower s j := by simp [lower,e]
    change (lower s i).card<(lower s j).card at h
    rw [same] at h
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (mono _ _ b)).elim

private def levels (h : Real3) : Fin 4 → ℝ := ![0,h.1,h.1+h.2.1,h.1+h.2.1+h.2.2]
private theorem as_interval {k : Shape} {v : Z3} (m : v∈positives k) (h : Real3) :
    ∃ i j : Fin 4, rd h v=levels h j-levels h i ∧
      ∀ q : Fin 4 → Fin 4, idot (gaps q) v=(q j).val-(q i).val := by
  have known : v=(1,0,0) ∨ v=(0,1,0) ∨ v=(0,0,1) ∨ v=(1,1,0) ∨ v=(0,1,1) ∨ v=(1,1,1) := by
    cases k <;> simp [positives,basis] at m <;> tauto
  rcases known with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,1,by simp [levels,rd],fun q => by simp [idot,dot,gaps]⟩
  · exact ⟨1,2,by simp [levels,rd],fun q => by simp [idot,dot,gaps]⟩
  · exact ⟨2,3,by simp [levels,rd],fun q => by simp [idot,dot,gaps]⟩
  · exact ⟨0,2,by simp [levels,rd],fun q => by simp [idot,dot,gaps]⟩
  · exact ⟨1,3,by simp [levels,rd]; ring,fun q => by simp [idot,dot,gaps]⟩
  · exact ⟨0,3,by simp [levels,rd],fun q => by simp [idot,dot,gaps]⟩

def validHeight (k : Shape) (h : Real3) := ∀ v∈positives k, rd h v≠0
/-- Equality holds for arbitrary real regular heights, not just the
enumerated integer probes. -/
theorem real_codes (k : Shape) : orbitCode k '' {h | validHeight k h} = (↑(modelVertices k) : Set Z3) := by
  rw [←model_eq]
  ext z; constructor
  · rintro ⟨h,reg,rfl⟩
    let q := ranks (levels h)
    have sign (v) (m : v∈positives k) :
        (0<idot (gaps q) v ↔ 0<rd h v) ∧ (idot (gaps q) v≠0) := by
      obtain ⟨i,j,rv,iv⟩ := as_interval m h
      have lt_iff (a b : Fin 4) : ((q a).val:ℤ)<(q b).val ↔ levels h a<levels h b := by
        exact (Int.ofNat_lt.trans (ranks_lt _ _ _))
      have neq := reg v m
      rw [rv] at neq
      rw [rv,iv,sub_pos,sub_pos]
      refine ⟨lt_iff i j,sub_ne_zero.mpr ?_⟩
      rcases lt_or_gt_of_ne (sub_ne_zero.mp neq) with lo|hi
      · exact ((lt_iff j i).mpr lo).ne
      · exact ((lt_iff i j).mpr hi).ne'
    let seq : Quad := (q 0,q 1,q 2,q 3)
    have swap : unpack seq=q := by funext i; fin_cases i <;> rfl
    refine mem_image.mpr ⟨seq,mem_filter.mpr ⟨mem_univ _,by rw [swap]; exact List.all_eq_true.mpr (fun v m => decide_eq_true (sign v m).2)⟩,?_⟩
    rw [swap]
    apply Finset.sum_congr rfl; intro v hv
    simp only [(sign v (List.mem_toFinset.mp hv)).1]
  · intro hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    let h : Real3 := ((gaps (unpack q)).1,(gaps (unpack q)).2.1,(gaps (unpack q)).2.2)
    have val (v : Z3) : rd h v=(idot (gaps (unpack q)) v:ℝ) := by simp [rd,h,idot,dot]
    refine ⟨h,fun v m => ?_,?_⟩
    · rw [val,Int.cast_ne_zero]; exact of_decide_eq_true (List.all_eq_true.mp (mem_filter.mp hq).2 _ m)
    · apply Finset.sum_congr rfl; intro v _
      simp [val]

end SquareHex.RootCodes
#print axioms SquareHex.RootCodes.codes_checked
#print axioms SquareHex.RootCodes.real_codes
