import E01MaterialSphereChecks
import NativeBareBodyRecovery

namespace SquareHex.E01Mass
open Set Census.Geometry Census.Geometry.Orientation SquareHex.MaterialMass SquareHex.KleinNearest
noncomputable section
abbrev Lift := Fin 4 → ℝ

/-- Future-unit coordinates in the chart used by the published census. -/
def normalized (p : Point) : Lift := fun j=>Orientation.coord p j/radius p
private def observe (c : Point) : Lift →ₗ[ℝ] ℝ where
  toFun z := (z 3-7*(c.val.x*z 0+c.val.y*z 1+c.val.z*z 2))/radius c
  map_add' := by intros;simp [div_eq_mul_inv];ring
  map_smul' := by intros;simp [div_eq_mul_inv];ring

private theorem observe_unit (c p : Point) : observe c (normalized p)=pairing c p := by
  simp [observe,normalized,Orientation.coord,pairing,V.dot,div_eq_mul_inv];ring

def coefficient (v : Code) (j : Fin 4) : ℝ :=
  let z := v.coeff[j.val]?.getD (0,0)
  ((z.1:ℝ)+z.2*Real.sqrt 33)/v.den

private theorem sum_coeff {v : Code} (four : v.coeff.length=4) :
    ∑ j : Fin 4,coefficient v j=v.mass := by
  obtain ⟨a,b,c,d,e⟩ := List.length_eq_four.mp four
  simp [Fin.sum_univ_four,coefficient,Code.mass,Code.a,Code.b,e,div_eq_mul_inv]
  ring

/-- A sphere read directly from the actual four lifted frame sites. -/
theorem pairing_of_code {v : Code} (four : v.coeff.length=4) (frame : Fin 4 → Point) {c p : Point}
    {r : ℝ} (sphere : ∀ j,pairing c (frame j)=r)
    (placed : normalized p=∑ j : Fin 4,coefficient v j • normalized (frame j)) :
    pairing c p=v.mass*r := by
  rw [←observe_unit,placed,map_sum,←sum_coeff four,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,observe_unit,sphere,smul_eq_mul]

/-- The set of nearest sites in a placed original E01 material list is
exactly its placed prototype list. Coordinates may name a point more than once. -/
theorem nearest_original (row : Fin 14) (a : Fin 44) (frame : Fin 4 → Point) (placed : Id → Point)
    (c : Point) (r : ℝ) (sphere : ∀ j, pairing c (frame j)=r)
    (coords : ∀ v ∈ originalList row a, normalized (placed v)=
      ∑ j : Fin 4,coefficient (code v) j • normalized (frame j)) :
    nearest (placed '' {v | v∈originalList row a}) c =
      placed '' {v | v∈model (atState row a)} := by
  let k:=atState row a
  have bound := original_binding row a
  have cert := classified row a
  have pos : 0<r := by
    rw [←sphere 0]
    exact div_pos (Census.ChamberNearest.Klein.mixedPositive _ _) (mul_pos (radius_pos _) (radius_pos _))
  have value {v} (hv : v∈originalList row a) : pairing c (placed v)=(code v).mass*r :=
    pairing_of_code (arity v) frame sphere (coords v hv)
  have member {v} (hv : v∈model k) : v∈originalList row a := bound.2 _ (cert.1 _ hv)
  have equal {v} (hv : v∈model k) : pairing c (placed v)=r := by
    rw [value (member hv),((cert.2 _ (cert.1 _ hv)).2).mpr hv,one_mul]
  have lb {v} (hv : v∈originalList row a) : r≤pairing c (placed v) := by
    rw [value hv];simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (cert.2 _ (bound.1 _ hv)).1 pos.le
  have existsModel : ∃ j, j∈model k := by
    cases hm : model k with
    | nil => have h:=model_inhabited k;rw [hm] at h;contradiction
    | cons hd tl => exact ⟨hd,List.mem_cons_self⟩
  ext p;constructor
  · rintro ⟨⟨v,hv,rfl⟩,minim⟩
    obtain ⟨j,hj⟩:=existsModel
    have upper := minim (placed j) (mem_image_of_mem placed (member hj))
    rw [equal hj,value hv] at upper
    have mass : (code v).mass≤1 := (mul_le_mul_iff_left₀ pos).mp (by simpa using upper)
    refine ⟨v,(cert.2 _ (bound.1 _ hv)).2.mp (le_antisymm mass (cert.2 _ (bound.1 _ hv)).1),rfl⟩
  · rintro ⟨v,hv,rfl⟩
    refine ⟨mem_image_of_mem _ (member hv),?_⟩
    rintro _ ⟨z,hz,rfl⟩;rw [equal hv];exact lb hz
end
end SquareHex.E01Mass
#print axioms SquareHex.E01Mass.pairing_of_code
#print axioms SquareHex.E01Mass.nearest_original
