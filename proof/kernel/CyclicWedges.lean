import FreeEdgeRigidity

/-! The metric certificate applied directly to cyclic sequences of polygonal
faces around edges. Wedges may be traversed in either direction. -/
namespace FreeInventory.Variable
open Real
noncomputable section

inductive FaceLabel | tri | quad | hex deriving DecidableEq, Repr

inductive Step : FaceLabel → Wedge → FaceLabel → Prop
  | t : Step .tri .t33 .tri
  | u₁ : Step .tri .u36 .hex
  | u₂ : Step .hex .u36 .tri
  | u₃ : Step .hex .u66 .hex
  | v₁ : Step .quad .v46 .hex
  | v₂ : Step .hex .v46 .quad
  | v₃ : Step .hex .v66 .hex

inductive Walk : FaceLabel → List Wedge → FaceLabel → Prop
  | nil (x) : Walk x [] x
  | cons {x y z w ws} : Step x w y → Walk y ws z → Walk x (w::ws) z

def counts (xs : List Wedge) : Row :=
  ⟨xs.count .t33,xs.count .u36,xs.count .u66,xs.count .v46,xs.count .v66⟩

theorem counts_size (ws : List Wedge) : (counts ws).size=ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => cases w <;> simp [counts,Row.size] at * <;> omega

theorem counts_angle (ws : List Wedge) (t : ℝ) : (counts ws).angle t=fanAngle ws t := by
  induction ws with
  | nil => simp [row_angle,counts,fanAngle]
  | cons w ws ih =>
    rw [row_angle] at ih ⊢
    rw [show fanAngle (w::ws) t = angle w t+fanAngle ws t by rfl,←ih]
    cases w <;> simp [counts] <;> ring

theorem counts_entry (ws : List Wedge) (w : Wedge) : (counts ws).entry w=ws.count w := by cases w <;> rfl

private def triBit (x : FaceLabel) := if x=.tri then 1 else 0
private def quadBit (x : FaceLabel) := if x=.quad then 1 else 0

private theorem crossings {x y : FaceLabel} {ws : List Wedge} (walk : Walk x ws y) :
    (ws.count .u36 + triBit x) % 2 = triBit y ∧ (ws.count .v46 + quadBit x) % 2 = quadBit y := by
  induction walk with
  | nil x => cases x <;> decide
  | cons edge _ ih => cases edge <;>
      simp [triBit,quadBit] at ih ⊢ <;> omega

private theorem no_bridge {x y : FaceLabel} {ws : List Wedge} (walk : Walk x ws y)
    (none : ws.count .u36=0) :
    (x=.tri → y=.tri ∧ ws.count .t33=ws.length) ∧
    (x≠.tri → y≠.tri ∧ ws.count .t33=0) := by
  induction walk with
  | nil x => cases x <;> simp
  | cons step _ ih =>
    cases step <;> simp_all

theorem closed_walk_row {x : FaceLabel} {ws : List Wedge} (walk : Walk x ws x)
    {t : ℝ} (ht : t∈domain) (closed : fanAngle ws t=2*π) : (counts ws).legal=true := by
  obtain ⟨l,h⟩ := fan_size ht ws closed
  obtain ⟨a,b⟩ := crossings walk
  have bridge := no_bridge walk
  simp only [Row.legal,decide_eq_true_eq,counts_size]
  simp only [counts]
  refine ⟨l,h,?_,?_,?_⟩
  · cases x <;> simp [triBit] at a <;> omega
  · cases x <;> simp [quadBit] at b <;> omega
  · by_cases none : ws.count .u36=0
    · obtain ⟨one,two⟩ := bridge none
      by_cases h : x=.tri
      · exact Or.inr (Or.inr (one h).2)
      · exact Or.inl (two h).2
    · exact Or.inr (Or.inl (Nat.pos_of_ne_zero none))

/-- Every wedge type of the three solids occurs in some cyclic face-label
walk closing by one full turn. Different wedges may occur on different edges. -/
def CyclicEdgeFans (t : ℝ) : Prop :=
  ∀ w, ∃ (f : FaceLabel) (ws : List Wedge), Walk f ws f ∧ w∈ws ∧ fanAngle ws t=2*π

theorem cyclic_implies_rows {t : ℝ} (ht : t∈domain) (fans : CyclicEdgeFans t) : FanCompatibility t := by
  intro w
  obtain ⟨f,ws,walk,mem,closed⟩ := fans w
  exact ⟨counts ws,closed_walk_row walk ht closed,
    by rw [counts_entry]; exact List.count_pos_iff.mpr mem,(counts_angle ws t).trans closed⟩

/-- At the surviving metric the angle sum alone already determines the five
multiplicities. This second finite test does not filter by face-label parity. -/
private def unfiltered : List Row := (List.range 12).flatMap fun a =>
  (List.range (12-a)).flatMap fun b =>
  (List.range (12-a-b)).flatMap fun c =>
  (List.range (12-a-b-c)).flatMap fun d =>
  (List.range (12-a-b-c-d)).map fun e => Row.mk a b c d e

private theorem bounded_mem (r : Row) (h : r.size≤11) : r∈unfiltered := by
  obtain ⟨a,b,c,d,e⟩ := r
  simp only [Row.size] at h
  simp only [unfiltered,List.mem_flatMap,List.mem_map,List.mem_range]
  exact ⟨a,by omega,b,by omega,c,by omega,d,by omega,e,by omega,rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem plain_scan : unfiltered.all (fun r => decide (2*unit<r.weight Certified.s15.lower ∨
    r.weight Certified.s15.upper<2*unit ∨ r.legal=true)) = true := by decide +kernel

theorem fixed_row_turn (r : Row) (cl : r.angle (1/9)=2*π) : r∈Certified.fixedFans := by
  have hi := (fan_size (by constructor <;> norm_num : (1/9:ℝ)∈domain) r.word cl).2
  have len : r.word.length=r.size := by simp [Row.word,Row.size,add_assoc]
  rw [len] at hi
  have test := of_decide_eq_true (List.all_eq_true.mp plain_scan r (bounded_mem r hi))
  have mid : (Certified.s15.t:ℝ)=1/9 := by norm_num [Certified.s15]
  obtain ⟨l,u⟩ := Certified.s15.weightBox Certified.s15_ok r
  rw [mid,cl] at l u
  have L : (r.weight Certified.s15.lower:ℝ)≤2*(unit:ℝ) := (mul_le_mul_iff_left₀ pi_pos).mp (by linarith only [l])
  have U : 2*(unit:ℝ)≤(r.weight Certified.s15.upper:ℝ) := (mul_le_mul_iff_left₀ pi_pos).mp (by linarith only [u])
  have a : r.weight Certified.s15.lower≤2*unit := by exact_mod_cast L
  have b : 2*unit≤r.weight Certified.s15.upper := by exact_mod_cast U
  rcases test with bad|bad|legal
  · omega
  · omega
  · exact (Certified.fixed_fans_iff r legal).mp cl

private def mixed : List Wedge := [.t33,.u36,.v46,.v46,.u36]
private def hexagonal : List Wedge := [.u66,.v66,.u66,.v66,.u66,.v66,.u66,.v66]
private theorem walk_mixed : Walk .tri mixed .tri :=
  .cons .t (.cons .u₁ (.cons .v₂ (.cons .v₁ (.cons .u₂ (.nil _)))))
private theorem walk_hexagonal : Walk .hex hexagonal .hex :=
  .cons .u₃ (.cons .v₃ (.cons .u₃ (.cons .v₃ (.cons .u₃ (.cons .v₃ (.cons .u₃ (.cons .v₃ (.nil _))))))))

private theorem at_fixed : CyclicEdgeFans (1/9) := by
  have A := (Certified.fixed_fans_iff (counts mixed) (by decide)).mpr (by decide)
  have B := (Certified.fixed_fans_iff (counts hexagonal) (by decide)).mpr (by decide)
  rw [counts_angle] at A B
  intro w
  cases w <;> first | exact ⟨_,mixed,walk_mixed,by decide,A⟩ | exact ⟨_,hexagonal,walk_hexagonal,by decide,B⟩

theorem cyclic_edge_cosine_iff {q : ℝ} (hq : 1<q) :
    CyclicEdgeFans (1/(1+q)) ↔ q=8 := by
  constructor
  · intro h
    have p : 0<1+q := by linarith
    exact (Certified.edge_cosine_iff hq).mp (cyclic_implies_rows
      ⟨by positivity,(div_le_iff₀ p).2 (by linarith)⟩ h)
  · rintro rfl; norm_num; exact at_fixed

#print axioms fixed_row_turn
#print axioms closed_walk_row
#print axioms cyclic_edge_cosine_iff
end
end FreeInventory.Variable
