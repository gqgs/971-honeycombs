import PolygonDevelopment

/-! Recovery of the bisector from a measured regular face of arbitrary size
and placement. The body is the actual intersection of all Klein supporting
halfspaces of the measured vertices. -/
namespace SquareHex.NativeWall
open Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon Set
noncomputable section

def delta (a b : Point) : R4 := unitLift b - unitLift a
def row (a b : Point) : R4 := fun j => (weight j : ℝ) * delta a b j
def bisector (a b : Point) : Set Point := {x | pairing x a = pairing x b}

def evalRow (l : R4) : R4 →ₗ[ℝ] ℝ where
  toFun := linear l
  map_add' u v := by simp [linear,mul_add,Finset.sum_add_distrib]
  map_smul' c u := by simp [linear,Finset.mul_sum,smul_eq_mul,mul_left_comm]

def value (l : R4) (p : Point) := evalRow l (unitLift p)

theorem wall_value (a b p : Point) : value (row a b) p = pairing p b - pairing p a := by
  rw [pair_sym p b,pair_sym p a,←lift_pair,←lift_pair]
  simp only [value,evalRow,row,delta,Pi.sub_apply,LinearMap.coe_mk,AddHom.coe_mk,
    linear,Projective.form,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem same_bisector {a b d e : Point} (h : delta a b = delta d e ∨ delta a b = -delta d e) :
    bisector a b = bisector d e := by
  ext p
  change pairing p a = pairing p b ↔ pairing p d = pairing p e
  have val (u v) : pairing p v - pairing p u = Projective.form (delta u v) (unitLift p) := by
    rw [←wall_value]; rfl
  rcases h with h|h
  · have eq := (val a b).trans ((congrArg (fun w => Projective.form w (unitLift p)) h).trans (val d e).symm)
    constructor <;> intro g <;> linarith
  · have neg : Projective.form (-delta d e) (unitLift p) = - Projective.form (delta d e) (unitLift p) := by simp [Projective.form,Finset.sum_neg_distrib]
    have eq := val a b
    rw [h,neg,←val d e] at eq
    constructor <;> intro g <;> linarith

theorem hull_by_value (S : Set Point) (x : Point) :
    x ∈ hull S ↔ ∀ l, (∀ p ∈ S, value l p ≤ 0) → value l x ≤ 0 := by
  have test (l : R4) (p : Point) : value l p ≤ 0 ↔ linear l (hom p.val) ≤ 0 := by
    have h : value l p = linear l (hom p.val) / radius p := by
      simp [value,evalRow,linear,unitLift,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
    rw [h,div_le_iff₀ (radius_pos p),zero_mul]
  constructor
  · intro h l hl; exact (test _ _).mpr (h l fun p hp => (test _ _).mp (hl p hp))
  · intro h l hl; exact (test _ _).mp (h l fun p hp => (test _ _).mpr (hl p hp))

private theorem midpoint_val (l : R4) (a b : Point) :
    value l (midpoint a b) * (radius (midpoint a b)*(radius a+radius b)) =
      (value l a+value l b)*(radius a*radius b) := by
  have v (p : Point) : value l p = linear l (hom p.val) / radius p := by
    simp [value,evalRow,linear,unitLift,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
  rw [v,v,v,affineLinear,affineLinear,affineLinear]
  change ((l 0 * (_ * a.val.x + _ * b.val.x) + l 1 * (_ * a.val.y + _ * b.val.y) +
    l 2 * (_ * a.val.z + _ * b.val.z) + l 3) / _) * _ = _
  dsimp [V.dot]; field_simp [(radius_pos a).ne',(radius_pos b).ne',
    (radius_pos (midpoint a b)).ne',(add_pos (radius_pos a) (radius_pos b)).ne']; ring

private theorem midpoint_le (l : R4) (a b : Point) :
    value l (midpoint a b) ≤ 0 ↔ value l a + value l b ≤ 0 := by
  have h := midpoint_val l a b
  have u := mul_pos (radius_pos (midpoint a b)) (add_pos (radius_pos a) (radius_pos b))
  have v := mul_pos (radius_pos a) (radius_pos b)
  constructor
  · intro le; by_contra! bad
    linarith only [h,mul_nonpos_of_nonpos_of_nonneg le u.le,mul_pos bad v]
  · intro le; by_contra! bad
    linarith only [h,mul_nonpos_of_nonpos_of_nonneg le v.le,mul_pos bad u]

def halfOrder (f : FaceLabel) : ℤ := match f with | .tri => 0 | .quad => 2 | .hex => 3
def even (f : FaceLabel) := f = .quad ∨ f = .hex

private theorem rec_val {f} (P : CyclicPolygon f) (l : R4) (i : ℤ) :
    value l (P.vertex (i+3)) = (integerStep f : ℝ)*value l (P.vertex (i+2)) -
       (integerStep f : ℝ)*value l (P.vertex (i+1)) + value l (P.vertex i) := by
  simpa only [value,map_add,map_sub,map_smul,smul_eq_mul] using congrArg (evalRow l) (P.next_lift i)

/-- Opposite sides of every measured square or hexagon have opposite
four-dimensional displacements of their *unit* lifts, in any frame. -/
theorem opposite_delta {f} (P : CyclicPolygon f) (kind : even f) (i : ℤ) :
    delta (P.vertex (i+halfOrder f)) (P.vertex (i+halfOrder f+1)) =
       -delta (P.vertex i) (P.vertex (i+1)) := by
  funext j
  have h0 := congrFun (P.next_lift i) j
  have h1 := congrFun (P.next_lift (i+1)) j
  rcases kind with rfl|rfl
  · simp [halfOrder,delta,integerStep] at h0 ⊢
    rw [show i+2+1=i+3 by omega]; linarith only [h0]
  · simp [halfOrder,delta,integerStep] at h0 h1 ⊢
    rw [show i+1+3=i+3+1 by omega,show i+1+2=i+3 by omega,show i+1+1=i+2 by omega] at h1
    linarith only [h0,h1]

theorem edge_strict {f} (P : CyclicPolygon f) (kind : even f) :
    1 < pairing (P.vertex 0) (P.vertex 1) := by
  rw [P.chord]
  have rad := P.nontrivial
  rcases kind with rfl | rfl
  · rw [show 2*Real.pi*(((1:ℤ)-0:ℤ):ℝ)/sides .quad = Real.pi/2 by norm_num [sides]; ring,
      Real.cos_pi_div_two]; nlinarith
  · rw [show 2*Real.pi*(((1:ℤ)-0:ℤ):ℝ)/sides .hex = Real.pi/3 by norm_num [sides]; ring,
      Real.cos_pi_div_three]; nlinarith

private theorem opposite_sum {f} (P : CyclicPolygon f) (k : even f) :
    value (row (P.vertex 0) (P.vertex 1)) (P.vertex (halfOrder f)) +
    value (row (P.vertex 0) (P.vertex 1)) (P.vertex (halfOrder f + 1)) = 0 := by
  let a := P.vertex 0
  let b := P.vertex 1
  let c := P.vertex (halfOrder f)
  let d := P.vertex (halfOrder f + 1)
  have h : delta c d = -delta a b := by simpa [a,b,c,d] using opposite_delta P k 0
  have neg (p : Point) : value (row c d) p = -value (row a b) p := by
    simp [value,evalRow,row,h,linear,Finset.sum_neg_distrib]
  change value (row a b) c + value (row a b) d = 0
  have u := neg c
  have v := neg d
  rw [wall_value,pair_self] at u v
  rw [pair_sym d c] at v
  linarith

private theorem adjusted (l w : R4) (t : ℝ) (p : Point) :
    value (l+t • w) p = value l p + t*value w p := by
  simp [value,evalRow,linear,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

private theorem vertex_bounds {f} (P : CyclicPolygon f) (kind : even f) (l : R4)
    (symm : value l (P.vertex 0) = value l (P.vertex 1))
    (start : value l (P.vertex 0)+value l (P.vertex 1) ≤ 0)
    (finish : value l (P.vertex (halfOrder f))+value l (P.vertex (halfOrder f+1)) ≤ 0)
    (i : Fin (order f)) : value l (P.point i) ≤ 0 := by
  have s0 := rec_val P l 0
  have s1 := rec_val P l 1
  have s2 := rec_val P l 2
  rcases kind with rfl|rfl
  · norm_num [halfOrder,integerStep] at finish s0
    fin_cases i <;> norm_num [CyclicPolygon.point] <;> linarith
  · norm_num [halfOrder,integerStep] at finish s0 s1 s2
    fin_cases i <;> norm_num [CyclicPolygon.point] <;> linarith

/-- The equidistant locus in the entire convex geodesic face is precisely
the geodesic hull of the two opposite edge midpoints. Both inclusions
hold for an arbitrary placement of the measured cyclic face. -/
theorem face_section {f} (P : CyclicPolygon f) (k : even f) :
    P.body ∩ bisector (P.vertex 0) (P.vertex 1) =
    hull {midpoint (P.vertex 0) (P.vertex 1),
      midpoint (P.vertex (halfOrder f)) (P.vertex (halfOrder f+1))} := by
  let a := P.vertex 0
  let b := P.vertex 1
  let c := P.vertex (halfOrder f)
  let d := P.vertex (halfOrder f+1)
  let w := row a b
  let u := pairing a b - 1
  have pos : 0 < u := sub_pos.mpr (edge_strict P k)
  have wa : value w a = u := by simp [w,u,wall_value,pair_self]
  have wb : value w b = -u := by rw [show w=row a b from rfl,wall_value,pair_self,pair_sym b a]; dsimp [u]; ring
  have wcd : value w c + value w d = 0 := opposite_sum P k
  ext x
  constructor
  · rintro ⟨inside,onWall⟩
    change pairing x a = pairing x b at onWall
    have wx : value w x = 0 := by rw [show w = row a b from rfl, wall_value,onWall,sub_self]
    apply (hull_by_value _ _).mpr
    intro l tested
    have e := (midpoint_le l a b).mp (tested _ (by simp [a,b]))
    have g := (midpoint_le l c d).mp (tested _ (by simp [c,d]))
    let t := (value l b-value l a)/(2*u)
    have cancel : t*(2*u)=value l b-value l a := div_mul_cancel₀ _ (by positivity)
    have allv := vertex_bounds P k (l+t • w) (by change value _ a=value _ b; rw [adjusted,adjusted,wa,wb]; linarith)
      (by change value _ a + value _ b ≤ 0; rw [adjusted,adjusted,wa,wb]; linarith)
      (by change value _ c + value _ d ≤ 0; rw [adjusted,adjusted]; nlinarith only [g,congrArg (t*·) wcd])
    have zx := (hull_by_value P.vertices x).mp inside (l+t • w) (fun _ ⟨i,hi⟩ => hi ▸ allv i)
    rwa [adjusted,wx,mul_zero,add_zero] at zx
  · intro hx
    have use := (hull_by_value _ _).mp hx
    have ends (l : R4) (p q : ℝ) (s : value l a+value l b ≤ p)
        (t : value l c+value l d ≤ q) (hp : p≤0) (hq : q≤0) : value l x ≤ 0 := by
      apply use; rintro _ (rfl|rfl)
      · exact (midpoint_le l a b).mpr (s.trans hp)
      · exact (midpoint_le l c d).mpr (t.trans hq)
    constructor
    · apply (hull_by_value P.vertices x).mpr
      intro l h
      have each (i : ℤ) := (hull_by_value _ _).mp (P.vertex_in_body i) l h
      exact ends l 0 0 (add_nonpos (each 0) (each 1)) (add_nonpos (each _) (each _)) le_rfl le_rfl
    · have ab : value w a+value w b=0 := by rw [wa,wb,add_neg_cancel]
      have down := ends w 0 0 ab.le wcd.le le_rfl le_rfl
      have neg (p : Point) : value (-w) p = -value w p := by simp [value,evalRow,linear,Finset.sum_neg_distrib]
      have up := ends (-w) 0 0 (by rw [neg,neg]; linarith) (by rw [neg,neg]; linarith) le_rfl le_rfl
      rw [neg] at up
      change pairing x a = pairing x b
      change value (row a b) x ≤ 0 at down
      change -value (row a b) x ≤ 0 at up
      rw [wall_value] at down up
      linarith


/-- In positively scaled homogeneous coordinates the sign of a linear
supporting test agrees with its ordinary affine Klein sign. -/
theorem value_scale (l : R4) (p : Point) : value l p * radius p = linear l (hom p.val) := by
  have e : value l p = linear l (hom p.val) / radius p := by
    simp [value,evalRow,linear,unitLift,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
  rw [e,div_mul_cancel₀ _ (radius_pos p).ne']

theorem hull_contains (S : Set Point) {p : Point} (hp : p ∈ S) : p ∈ hull S :=
  fun _ h => h p hp

/-- A support plane that meets the bisected face contains a whole
native edge, either the initial side or its opposite. -/
theorem support_contact {f} (P : CyclicPolygon f) (k : even f) (l : R4)
    (support : ∀ p ∈ P.body, value l p ≤ 0) {x : Point}
    (hx : x ∈ P.body ∩ bisector (P.vertex 0) (P.vertex 1)) (touch : value l x = 0) :
    (value l (P.vertex 0)=0 ∧ value l (P.vertex 1)=0) ∨
    (value l (P.vertex (halfOrder f))=0 ∧ value l (P.vertex (halfOrder f+1))=0) := by
  classical
  let a := midpoint (P.vertex 0) (P.vertex 1)
  let b := midpoint (P.vertex (halfOrder f)) (P.vertex (halfOrder f+1))
  let S : Set Point := {a,b}
  have pts (i : ℤ) := support _ (P.vertex_in_body i)
  have am := (midpoint_le l (P.vertex 0) (P.vertex 1)).mpr (add_nonpos (pts _) (pts _))
  have bm := (midpoint_le l (P.vertex (halfOrder f)) (P.vertex (halfOrder f+1))).mpr
    (add_nonpos (pts _) (pts _))
  have inp : x ∈ hull S := face_section P k ▸ hx
  have hit := Census.SiteSolids.exposed_vertices S (by simp [S]) l
    (fun p hp => by
      rw [←value_scale]; apply mul_nonpos_of_nonpos_of_nonneg _ (radius_pos _).le
      rcases hp with rfl|rfl
      · exact am
      · exact bm) inp (by rw [←value_scale,touch,zero_mul])
  have witness : ∃ p ∈ S, linear l (hom p.val)=0 := by
    by_contra! empty
    have bad := hit (four 0 0 0 1) (fun _ h => (empty _ h.1 h.2).elim)
    rw [affineLinear] at bad
    norm_num [four,V.dot,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide] at bad
  have both (u v : Point) (hu : value l u ≤ 0) (hv : value l v ≤ 0)
      (eq : linear l (hom (midpoint u v).val)=0) : value l u=0 ∧ value l v=0 := by
    rw [←value_scale,mul_eq_zero] at eq
    have zero := eq.resolve_right (radius_pos _).ne'
    have m := midpoint_val l u v
    rw [zero,zero_mul,zero_eq_mul] at m
    have add := m.resolve_right (mul_pos (radius_pos u) (radius_pos v)).ne'
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p,hp,e⟩ := witness
  rcases hp with rfl|rfl
  · exact Or.inl (both _ _ (pts _) (pts _) e)
  · exact Or.inr (both _ _ (pts _) (pts _) e)

def shifted {f} (P : CyclicPolygon f) (t : ℤ) : CyclicPolygon f where
  center := P.center
  vertex i := P.vertex (t+i)
  period i := by simpa [add_assoc] using P.period (t+i)
  radial := P.radial
  nontrivial := P.nontrivial
  circum _ := P.circum _
  centralGram i j := by rw [P.centralGram,show (t+j)-(t+i)=j-i by abel]

theorem shifted_body {f} (P : CyclicPolygon f) (t : ℤ) : (shifted P t).body=P.body := by
  ext x
  constructor
  · intro hx l hl
    apply hx l
    rintro _ ⟨i,rfl⟩
    exact P.vertex_in_body (t+i.val) l hl
  · intro hx l hl
    apply hx l
    rintro _ ⟨i,rfl⟩
    have p := (shifted P t).vertex_in_body ((i.val:ℤ)-t) l hl
    simpa [shifted,CyclicPolygon.point] using p

theorem endpoints_distinct {f} (P : CyclicPolygon f) (h : even f) : P.vertex 0 ≠ P.vertex 1 := by
  intro e
  have ne := edge_strict P h
  rw [e,pair_self] at ne
  exact (lt_irrefl _) ne


/-- No measured vertex of a square or hexagon lies on the plane that
bisects one of its sides. -/
theorem vertices_avoid {f} (P : CyclicPolygon f) (k : even f) {p : Point} (hp : p∈P.vertices) :
    p ∉ bisector (P.vertex 0) (P.vertex 1) := by
  obtain ⟨i,rfl⟩ := hp
  let w := row (P.vertex 0) (P.vertex 1)
  let u := pairing (P.vertex 0) (P.vertex 1)-1
  have pos : 0<u := sub_pos.mpr (edge_strict P k)
  have a : value w (P.vertex 0)=u := by simp [w,u,wall_value,pair_self]
  have b : value w (P.vertex 1)= -u := by
    simp only [w,u,wall_value,pair_self,pair_sym (P.vertex 1) (P.vertex 0)]; ring
  have h := opposite_sum P k
  change value w _+value w _=0 at h
  have s0 := rec_val P w 0
  have s1 := rec_val P w 1
  have s2 := rec_val P w 2
  intro wall
  have z : value w (P.point i)=0 := by
    change pairing _ _=pairing _ _ at wall
    rw [show w = _ from rfl,wall_value,wall,sub_self]
  rcases k with rfl|rfl
  · norm_num [halfOrder,integerStep] at h s0
    fin_cases i <;> norm_num [CyclicPolygon.point] at z <;> linarith
  · norm_num [halfOrder,integerStep] at h s0 s1 s2
    fin_cases i <;> norm_num [CyclicPolygon.point] at z <;> linarith


/-- The only boundary sides with endpoints on opposite sides of the
recovered plane are its initial and opposite edges. This also identifies
their signed four-vector displacements. -/
theorem crossed_side {f} (P : CyclicPolygon f) (k : even f) (j : ℤ)
    (crossing : value (row (P.vertex 0) (P.vertex 1)) (P.vertex j) *
      value (row (P.vertex 0) (P.vertex 1)) (P.vertex (j+1)) < 0) :
    delta (P.vertex j) (P.vertex (j+1)) = delta (P.vertex 0) (P.vertex 1) ∨
    delta (P.vertex j) (P.vertex (j+1)) = -delta (P.vertex 0) (P.vertex 1) := by
  let n : ℤ := order f
  have np : 0<n := by rcases k with rfl|rfl <;> norm_num [n,order]
  have per : Function.Periodic P.vertex n := by intro z; cases f <;> exact P.period z
  let r : Fin (order f) := ⟨(j%n).toNat,by have := Int.emod_lt_of_pos j np; omega⟩
  have shift (s : ℤ) : P.vertex (j+s) = P.vertex ((r.val:ℤ)+s) := by
    have rr : (r.val:ℤ)=j%n := Int.toNat_of_nonneg (Int.emod_nonneg j np.ne')
    have eq : j+s=((r.val:ℤ)+s)+(j/n)*n := by rw [rr]; linarith only [Int.emod_add_ediv_mul j n]
    exact (congrArg P.vertex eq).trans (per.int_mul (j/n) _)
  have self := shift 0
  simp only [add_zero] at self
  rw [self,shift 1] at crossing ⊢
  suffices test : (r.val:ℤ)=0 ∨ (r.val:ℤ)=halfOrder f by
    rcases test with e|e
    · left; rw [e,zero_add]
    · right; simpa [e] using opposite_delta P k 0
  let w := row (P.vertex 0) (P.vertex 1)
  let u := pairing (P.vertex 0) (P.vertex 1)-1
  have pos : 0<u := sub_pos.mpr (edge_strict P k)
  have a : value w (P.vertex 0)=u := by simp [w,u,wall_value,pair_self]
  have b : value w (P.vertex 1)= -u := by
    simp only [w,u,wall_value,pair_self,pair_sym (P.vertex 1) (P.vertex 0)]; ring
  have h := opposite_sum P k
  change value w _+value w _=0 at h
  have s0 := rec_val P w 0
  have s1 := rec_val P w 1
  have s2 := rec_val P w 2
  change value w _ * value w _ < 0 at crossing
  have cycle := P.period 0
  generalize r = i at crossing ⊢
  rcases k with rfl|rfl
  · norm_num [halfOrder,integerStep] at h s0 cycle
    fin_cases i <;> norm_num [halfOrder] at crossing ⊢
    all_goals try rw [cycle] at crossing
    all_goals rcases mul_neg_iff.mp crossing with c|c <;> rcases c with ⟨l,m⟩ <;> linarith
  · norm_num [halfOrder,integerStep] at h s0 s1 s2 cycle
    fin_cases i <;> norm_num [halfOrder] at crossing ⊢
    all_goals try rw [cycle] at crossing
    all_goals rcases mul_neg_iff.mp crossing with c|c <;> rcases c with ⟨l,m⟩ <;> linarith

end
end SquareHex.NativeWall

#print axioms SquareHex.NativeWall.opposite_delta
#print axioms SquareHex.NativeWall.face_section
#print axioms SquareHex.NativeWall.support_contact
#print axioms SquareHex.NativeWall.vertices_avoid
#print axioms SquareHex.NativeWall.crossed_side
