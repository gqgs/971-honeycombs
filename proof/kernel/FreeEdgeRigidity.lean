import FanAnchors
import FanChecksA
import FanChecksB
import FanChecksC
import FanChecksD

namespace FreeInventory.Variable.Certified
open Real
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem unique_edge_parameter {t : ℝ} (pos : 0<t) (lim : t<1/2) (fans : FanCompatibility t) : t=1/9 := by
  by_contra off
  have lo00 : (s00.t:ℝ) ≤ t := by norm_num [s00]; exact pos.le
  by_cases cut : t ≤ (s01.t:ℝ)
  · apply (exclude_slice s00_ok s01_ok slice00 lo00 cut _ _) fans
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨closes_0_32100,?_⟩
        norm_num [s00]; exact pos
      · refine ⟨closes_0_60000,?_⟩
        norm_num [s00]; exact pos
    · simp
  have lo01 : (s01.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s02.t:ℝ)
  · apply (exclude_slice s01_ok s02_ok slice01 lo01 cut _ _) fans
    · simp
    · simp
  have lo02 : (s02.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s03.t:ℝ)
  · apply (exclude_slice s02_ok s03_ok slice02 lo02 cut _ _) fans
    · simp
    · simp
  have lo03 : (s03.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s04.t:ℝ)
  · apply (exclude_slice s03_ok s04_ok slice03 lo03 cut _ _) fans
    · simp
    · simp
  have lo04 : (s04.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s05.t:ℝ)
  · apply (exclude_slice s04_ok s05_ok slice04 lo04 cut _ _) fans
    · simp
    · simp
  have lo05 : (s05.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s06.t:ℝ)
  · apply (exclude_slice s05_ok s06_ok slice05 lo05 cut _ _) fans
    · simp
    · simp
  have lo06 : (s06.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s07.t:ℝ)
  · apply (exclude_slice s06_ok s07_ok slice06 lo06 cut _ _) fans
    · simp
    · simp
  have lo07 : (s07.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s08.t:ℝ)
  · apply (exclude_slice s07_ok s08_ok slice07 lo07 cut _ _) fans
    · simp
    · simp
  have lo08 : (s08.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s09.t:ℝ)
  · apply (exclude_slice s08_ok s09_ok slice08 lo08 cut _ _) fans
    · simp
    · simp
  have lo09 : (s09.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s10.t:ℝ)
  · apply (exclude_slice s09_ok s10_ok slice09 lo09 cut _ _) fans
    · simp
    · simp
  have lo10 : (s10.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s11.t:ℝ)
  · apply (exclude_slice s10_ok s11_ok slice10 lo10 cut _ _) fans
    · simp
    · simp
  have lo11 : (s11.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s12.t:ℝ)
  · apply (exclude_slice s11_ok s12_ok slice11 lo11 cut _ _) fans
    · simp
    · simp
  have lo12 : (s12.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s13.t:ℝ)
  · apply (exclude_slice s12_ok s13_ok slice12 lo12 cut _ _) fans
    · simp
    · simp
  have lo13 : (s13.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s14.t:ℝ)
  · apply (exclude_slice s13_ok s14_ok slice13 lo13 cut _ _) fans
    · simp
    · simp
  have lo14 : (s14.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s15.t:ℝ)
  · apply (exclude_slice s14_ok s15_ok slice14 lo14 cut _ _) fans
    · simp
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨closes_15_12020,?_⟩
        have ne : t≠(s15.t:ℝ) := by norm_num [s15]; exact off
        exact lt_of_le_of_ne cut ne
      · refine ⟨closes_15_12102,?_⟩
        have ne : t≠(s15.t:ℝ) := by norm_num [s15]; exact off
        exact lt_of_le_of_ne cut ne
  have lo15 : (s15.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s16.t:ℝ)
  · apply (exclude_slice s15_ok s16_ok slice15 lo15 cut _ _) fans
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨closes_15_12020,?_⟩
        have ne : (s15.t:ℝ)≠t := by norm_num [s15]; exact Ne.symm off
        exact lt_of_le_of_ne lo15 ne
      · refine ⟨closes_15_12102,?_⟩
        have ne : (s15.t:ℝ)≠t := by norm_num [s15]; exact Ne.symm off
        exact lt_of_le_of_ne lo15 ne
    · simp
  have lo16 : (s16.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s17.t:ℝ)
  · apply (exclude_slice s16_ok s17_ok slice16 lo16 cut _ _) fans
    · simp
    · simp
  have lo17 : (s17.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s18.t:ℝ)
  · apply (exclude_slice s17_ok s18_ok slice17 lo17 cut _ _) fans
    · simp
    · simp
  have lo18 : (s18.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s19.t:ℝ)
  · apply (exclude_slice s18_ok s19_ok slice18 lo18 cut _ _) fans
    · simp
    · simp
  have lo19 : (s19.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s20.t:ℝ)
  · apply (exclude_slice s19_ok s20_ok slice19 lo19 cut _ _) fans
    · simp
    · simp
  have lo20 : (s20.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s21.t:ℝ)
  · apply (exclude_slice s20_ok s21_ok slice20 lo20 cut _ _) fans
    · simp
    · simp
  have lo21 : (s21.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s22.t:ℝ)
  · apply (exclude_slice s21_ok s22_ok slice21 lo21 cut _ _) fans
    · simp
    · simp
  have lo22 : (s22.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s23.t:ℝ)
  · apply (exclude_slice s22_ok s23_ok slice22 lo22 cut _ _) fans
    · simp
    · simp
  have lo23 : (s23.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s24.t:ℝ)
  · apply (exclude_slice s23_ok s24_ok slice23 lo23 cut _ _) fans
    · simp
    · simp
  have lo24 : (s24.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s25.t:ℝ)
  · apply (exclude_slice s24_ok s25_ok slice24 lo24 cut _ _) fans
    · simp
    · simp
  have lo25 : (s25.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s26.t:ℝ)
  · apply (exclude_slice s25_ok s26_ok slice25 lo25 cut _ _) fans
    · simp
    · simp
  have lo26 : (s26.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s27.t:ℝ)
  · apply (exclude_slice s26_ok s27_ok slice26 lo26 cut _ _) fans
    · simp
    · simp
  have lo27 : (s27.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s28.t:ℝ)
  · apply (exclude_slice s27_ok s28_ok slice27 lo27 cut _ _) fans
    · simp
    · simp
  have lo28 : (s28.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s29.t:ℝ)
  · apply (exclude_slice s28_ok s29_ok slice28 lo28 cut _ _) fans
    · simp
    · simp
  have lo29 : (s29.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s30.t:ℝ)
  · apply (exclude_slice s29_ok s30_ok slice29 lo29 cut _ _) fans
    · simp
    · simp
  have lo30 : (s30.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s31.t:ℝ)
  · apply (exclude_slice s30_ok s31_ok slice30 lo30 cut _ _) fans
    · simp
    · simp
  have lo31 : (s31.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s32.t:ℝ)
  · apply (exclude_slice s31_ok s32_ok slice31 lo31 cut _ _) fans
    · simp
    · simp
  have lo32 : (s32.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s33.t:ℝ)
  · apply (exclude_slice s32_ok s33_ok slice32 lo32 cut _ _) fans
    · simp
    · simp
  have lo33 : (s33.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s34.t:ℝ)
  · apply (exclude_slice s33_ok s34_ok slice33 lo33 cut _ _) fans
    · simp
    · simp
  have lo34 : (s34.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s35.t:ℝ)
  · apply (exclude_slice s34_ok s35_ok slice34 lo34 cut _ _) fans
    · simp
    · simp
  have lo35 : (s35.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s36.t:ℝ)
  · apply (exclude_slice s35_ok s36_ok slice35 lo35 cut _ _) fans
    · simp
    · simp
  have lo36 : (s36.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  by_cases cut : t ≤ (s37.t:ℝ)
  · apply (exclude_slice s36_ok s37_ok slice36 lo36 cut _ _) fans
    · simp
    · simp
  have lo37 : (s37.t:ℝ) ≤ t := (lt_of_not_ge cut).le
  have cut : t ≤ (s38.t:ℝ) := by norm_num [s38]; exact lim.le
  apply (exclude_slice s37_ok s38_ok slice37 lo37 cut _ _) fans
  · simp
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨closes_38_12100,?_⟩
      norm_num [s38]; exact lim
    · refine ⟨closes_38_22000,?_⟩
      norm_num [s38]; exact lim
def fixedFans : List Row := [⟨0,0,2,4,0⟩,⟨0,0,3,2,2⟩,⟨0,0,4,0,4⟩,⟨1,2,0,2,0⟩,⟨1,2,1,0,2⟩]
private theorem fixed_check : rows.all (fun r => decide (2*unit < r.weight s15.lower ∨ r.weight s15.upper < 2*unit ∨ r∈fixedFans))=true := by decide +kernel
theorem fixed_fans_iff (r : Row) (h : r.legal=true) :
    r.angle (1/9) = 2*π ↔ r∈fixedFans := by
  have id : (s15.t:ℝ)=1/9 := by norm_num [s15]
  rw [←id]
  constructor
  · intro eq
    have ⟨l,u⟩ := s15.weightBox s15_ok r
    rw [eq] at l u
    have L : (r.weight s15.lower:ℝ)≤2*(unit:ℝ) := (mul_le_mul_iff_left₀ pi_pos).mp (by linarith only [l])
    have U : 2*(unit:ℝ)≤(r.weight s15.upper:ℝ) := (mul_le_mul_iff_left₀ pi_pos).mp (by linarith only [u])
    have A : r.weight s15.lower≤2*unit := by exact_mod_cast L
    have B : 2*unit≤r.weight s15.upper := by exact_mod_cast U
    have test := of_decide_eq_true (List.all_eq_true.mp fixed_check r ((mem_rows r).mpr h))
    rcases test with bad|bad|good <;> first | omega | exact good
  · intro hit
    simp only [fixedFans,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl
    · exact closes_15_00240
    · exact closes_15_00322
    · exact closes_15_00404
    · exact closes_15_12020
    · exact closes_15_12102
theorem fan_compatible_iff {t : ℝ} (pos : 0<t) (lim : t<1/2) :
    FanCompatibility t ↔ t=1/9 := by
  refine ⟨unique_edge_parameter pos lim,?_⟩
  rintro rfl w
  cases w
  · refine ⟨⟨1,2,0,2,0⟩,by decide,by decide, (fixed_fans_iff _ (by decide)).2 (by decide)⟩
  · refine ⟨⟨1,2,0,2,0⟩,by decide,by decide, (fixed_fans_iff _ (by decide)).2 (by decide)⟩
  · refine ⟨⟨0,0,2,4,0⟩,by decide,by decide, (fixed_fans_iff _ (by decide)).2 (by decide)⟩
  · refine ⟨⟨0,0,2,4,0⟩,by decide,by decide, (fixed_fans_iff _ (by decide)).2 (by decide)⟩
  · refine ⟨⟨0,0,3,2,2⟩,by decide,by decide, (fixed_fans_iff _ (by decide)).2 (by decide)⟩
theorem edge_cosine_iff {q : ℝ} (h : 1<q) : FanCompatibility (1/(1+q)) ↔ q=8 := by
  have p : 0<1+q := by linarith
  rw [fan_compatible_iff (by positivity) ((div_lt_iff₀ p).2 (by linarith))]
  constructor
  · intro e; apply (div_eq_iff p.ne').mp at e; linarith
  · rintro rfl; norm_num

#print axioms unique_edge_parameter
#print axioms fixed_fans_iff
#print axioms fan_compatible_iff
#print axioms edge_cosine_iff
end
end FreeInventory.Variable.Certified
