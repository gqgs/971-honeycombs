import MixedCornerActions

/-! Identify the four homogeneous chamber rays with positive multiples of
the sums of the actual unit lifts of the ranked material vertex sets. -/
namespace SquareHex.MixedMoves.Material
open Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon SquareHex.RootCodes Set
noncomputable section

def level (t : I4) (v : SquareHex.RootCodes.Z3) := if t<2 then v.2.2+1 else v.2.1+2
def codes (t r : I4) : Finset SquareHex.RootCodes.Z3 :=
  if r=0 then {siteCode t 0} else if r=1 then {siteCode t 0,siteCode t 1}
  else if r=2 then (modelVertices (shape t)).filter (fun v=>level t v=0)
  else modelVertices (shape t)

def homogeneous (v : SquareHex.RootCodes.Z3) : I4→ℤ := ![v.1,v.2.1,v.2.2,1]
def mass (t r : I4) : ℤ := ∑ i,Panels.weights t r i

theorem material_support : ∀ t : I4,
    (∀ v∈modelVertices (shape t),0≤level t v) ∧
    (∀ i : I4,(siteCode t i∈codes t 2 ↔ i≠3)) ∧
    (codes t 2).card=(if t=1 then 6 else 4) ∧
    (∀ r, codes t r⊆modelVertices (shape t) ∧ 0<(codes t r).card ∧ 0<mass t r) := by
  intro t; fin_cases t <;> decide

private theorem bary : ∀ t r j, ((codes t r).card:ℤ)*
    (∑ i,Panels.weights t r i*homogeneous (siteCode t i) j)=
    mass t r*(∑ v∈codes t r,homogeneous v j) := by decide

private def axes (k : Shape) (q : ℝ) : I4→R4 :=
  fun i=>if i=3 then four 0 0 0 (commonTime k q) else
    let v := spatial k (if i=0 then (1,0,0) else if i=1 then (0,1,0) else (0,0,1))
    four (spatialScale q*v.x) (spatialScale q*v.y) (spatialScale q*v.z) 0
def materialLift (k : Shape) (q : ℝ) (v : SquareHex.RootCodes.Z3) : R4 :=
  combine (fun i=>(homogeneous v i:ℝ)) (axes k q)

theorem lifted (k : Shape) (q : ℝ) (v : ModelIndex k) :
    materialLift k q v.val=unitLift (prototypePoint k q v) := by
  rw [prototype_lift]
  funext i
  cases k <;> fin_cases i <;>
    simp +decide [materialLift,combine,homogeneous,axes,spatial,prototypeLift,four,Fin.sum_univ_four] <;> ring

theorem center_sum (b : Bool) (t r : I4) :
    ((codes t r).card:ℝ) • Panels.ray b t r=
      (mass t r:ℝ) • ∑ v∈codes t r,materialLift (shape t) (length b) v := by
  have atSite (i) : frame b t i=materialLift (shape t) (length b) (siteCode t i) :=
    (lifted _ _ ⟨_,_⟩).symm
  have coeff (j) : ((codes t r).card:ℝ)*(∑ i,(Panels.weights t r i:ℝ)*(homogeneous (siteCode t i) j:ℝ))=
      (mass t r:ℝ)*(∑ v∈codes t r,(homogeneous v j:ℝ)) := by exact_mod_cast bary t r j
  unfold Panels.ray
  simp only [combine,atSite,materialLift,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm,Finset.sum_comm (s:=codes t r)]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_smul,←Finset.sum_smul]
  congr 1
  simpa only [Finset.mul_sum,mul_assoc] using coeff j

/-- At the actual physical placement, the chosen corner is precisely the
projective sum of its material vertex lifts. The rank-two sets contain the
four or six vertices on the indicated supporting code plane. -/
theorem material_center (g : GroupOfMotions) (b : Bool) (t r : I4) :
    ∃ a : ℝ,0<a ∧
      (∑ v∈codes t r,motionLift (representation.motion g) (materialLift (shape t) (length b) v))=
        a • unitLift ((representation.motion g).toEquiv (KleinFans.sourcePoint b t r)) := by
  obtain ⟨c,pos,eq⟩ := KleinFans.source_scale b t r
  have good := (material_support t).2.2.2 r
  have m : 0<(mass t r:ℝ) := by exact_mod_cast good.2.2
  have n : 0<((codes t r).card:ℝ) := by exact_mod_cast good.2.1
  refine ⟨(mass t r:ℝ)⁻¹*((codes t r).card*c),mul_pos (inv_pos.mpr m) (mul_pos n pos),?_⟩
  have h := congrArg (fun z=>motionLift (representation.motion g) z) (center_sum b t r)
  simp only [eq,map_smul,motion_lift,map_sum] at h
  rw [←smul_smul,←smul_smul,h,smul_smul,inv_mul_cancel₀ m.ne',one_smul]

end
end SquareHex.MixedMoves.Material
#print axioms SquareHex.MixedMoves.Material.material_support
#print axioms SquareHex.MixedMoves.Material.lifted
#print axioms SquareHex.MixedMoves.Material.material_center
