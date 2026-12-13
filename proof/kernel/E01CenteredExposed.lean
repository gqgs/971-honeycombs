import E01CenteredPlacement
import E01CornerNormals
namespace SquareHex.E01Mass.Centered
open Set SquareHex.MaterialMass SquareHex.KleinNearest Census.Geometry Census.Geometry.Orientation
noncomputable section

/-- A strict linear support, in actual Klein coordinates. -/
def form (t : Fin 4) (n : Normal) : Triple →ₗ[ℝ] ℝ where
  toFun p := n.1*p.1 + (if t=0 then (n.2.1:ℝ) else (n.1+2*(n.2.1:ℝ))/Real.sqrt 3)*p.2.1+n.2.2*p.2.2
  map_add' := by intros;by_cases h : t=0 <;> simp [h] <;> ring
  map_smul' := by intros;by_cases h : t=0 <;> simp [h] <;> ring

private theorem raw_read (t : Fin 4) (n : Normal) (v : Code) :
    form t n (xyz (raw t v))=value (heightNumerator n t v) := by
  by_cases h : t=0
  · simp [form,xyz,raw,h,heightNumerator]
  · simp [form,xyz,raw,h,heightNumerator]
    field_simp [show Real.sqrt (3:ℝ)≠0 by positivity]
    ring

private theorem total_pos {k : Key} {i : Id} (hi : i∈material k) : 0<value (total (code i)) := by
  have hd : (0:ℝ)<(code i).den := by exact_mod_cast (unit_codes k i hi).1
  have h:=(certified k).2 i hi
  have m : 1≤(code i).mass := by
    by_cases e : i∈model k
    · rw [if_pos e] at h;exact (on_mass h).ge
    · rw [if_neg e] at h;exact (outside_mass h).le
  change 1≤value (total (code i))/(code i).den at m
  have q:=(le_div_iff₀ hd).mp m;linarith

private theorem xyz_mult (s : ℝ) (v : V) : xyz (mult s v)=s • xyz v := rfl

theorem support_read {k : Key} {i : Id} (n : Normal) (hi : i∈material k) :
    form (tag k) n (flat (placement k i)) =
      (spatialScale / centerTime (tag k))*
      (value (heightNumerator n (tag k) (code i)) / value (total (code i))) := by
  unfold placement
  rw [dif_pos hi]
  change form (tag k) n (xyz (mult _ (mult _ (raw _ _))))=_
  rw [xyz_mult,xyz_mult,map_smul,map_smul,raw_read]
  simp only [smul_eq_mul,mul_inv_rev,div_eq_mul_inv]
  ring

theorem strict_support {k : Key} {i j : Id} (hi : i∈material k) (hj : j∈material k) (diff : i≠j) :
    form (tag k) (normal k i) (flat (placement k j)) <
      form (tag k) (normal k i) (flat (placement k i)) := by
  rw [support_read _ hj,support_read _ hi]
  apply mul_lt_mul_of_pos_left _ (div_pos (Real.sqrt_pos.mpr (by
    change 0<2*delta/7;unfold delta;positivity)) (centerTime_pos _))
  apply (div_lt_div_iff₀ (total_pos hj) (total_pos hi)).mpr
  have pos:=value_pos (strict_normals k i hi j hj diff)
  simpa only [gap,value_sub,value_mul,sub_pos] using pos

theorem injective_material (k : Key) :
    InjOn (placement k) {i | i∈material k} := by
  intro i hi j hj e
  by_contra d
  have s:=strict_support hi hj d
  rw [e] at s
  exact lt_irrefl _ s

def cloud (k : Key) : Set Point := placement k '' {i | i∈material k}

private theorem corner_of_unique {S : Set Triple} {p : Triple} (hp : p∈S) (f : Triple →ₗ[ℝ] ℝ)
    (unique : ∀ x∈S,x≠p → f x<f p) :
    p∈(convexHull ℝ S).extremePoints ℝ := by
  let L : Set Triple:={x | f x < f p}
  let K : Set Triple := L ∪ {p}
  have weak (x) (hx : x∈K) : f x≤f p := by
    rcases hx with low|rfl
    · exact le_of_lt low
    · exact le_rfl
  have cv : Convex ℝ K := by
    intro a ha b hb s t hs ht sum
    by_cases eqs : s=0
    · subst s;simp_all
    by_cases eqt : t=0
    · subst t;simp_all
    rcases lt_or_eq_of_le (weak a ha) with la|ea
    · left;change f (s • a + t • b)<f p
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      linarith only [mul_lt_mul_of_pos_left la (lt_of_le_of_ne hs (Ne.symm eqs)),
        mul_le_mul_of_nonneg_left (weak b hb) ht,congrArg (fun z : ℝ=>z*f p) sum]
    rcases lt_or_eq_of_le (weak b hb) with lb|eb
    · left;change f (s • a + t • b)<f p
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ea]
      linarith only [mul_lt_mul_of_pos_left lb (lt_of_le_of_ne ht (Ne.symm eqt)),
        congrArg (fun z : ℝ=>z*f p) sum]
    have ea' : a=p := ha.resolve_left (fun h=>(ne_of_lt h) ea)
    have eb' : b=p := hb.resolve_left (fun h=>(ne_of_lt h) eb)
    rw [ea',eb',←add_smul,sum,one_smul];exact Or.inr rfl
  have hull : convexHull ℝ S ⊆ K := convexHull_min (fun x hx=>by
    by_cases e : x=p
    · exact Or.inr e
    · exact Or.inl (unique x hx e)) cv
  apply mem_extremePoints_iff_left.mpr
  refine ⟨subset_convexHull ℝ S hp,?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,sum,seg⟩
  have l:=hull hx;have r:=hull hy
  apply l.resolve_left
  intro low
  have e:=congrArg f seg
  simp only [map_add,map_smul,smul_eq_mul] at e
  linarith only [e,mul_lt_mul_of_pos_left low ha,mul_le_mul_of_nonneg_left (weak y r) hb.le,
    congrArg (fun z : ℝ=>z*f p) sum]

/-- Every placed material site, including foreign sites, is an actual extreme
point of its local cloud hull. The assertion holds for each smaller subcloud. -/
theorem cloud_extremes {k : Key} {S : Set Point} (sub : S⊆cloud k) :
    (convexHull ℝ (flat '' S)).extremePoints ℝ = flat '' S := by
  apply extremePoints_convexHull_subset.antisymm
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨i,hi,rfl⟩:=sub hp
  apply corner_of_unique (mem_image_of_mem _ hp) (form (tag k) (normal k i))
  rintro _ ⟨y,hy,rfl⟩ diff
  obtain ⟨j,hj,rfl⟩:=sub hy
  apply strict_support hi hj
  rintro rfl;exact diff rfl

end
end SquareHex.E01Mass.Centered
#print axioms SquareHex.E01Mass.Centered.strict_support
#print axioms SquareHex.E01Mass.Centered.injective_material
#print axioms SquareHex.E01Mass.Centered.cloud_extremes
