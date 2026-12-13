import E01CenteredBareHull
namespace SquareHex.E01Mass.Centered
open Set Census.Geometry Census.Geometry.Orientation SquareHex.MaterialMass
open private fromUnit_radius from E01CenteredPlacement
open private observe observe_unit from E01KleinSphereReading
noncomputable section

/-- Original (ordered, not axis-reordered) frame dictionary indices. -/
def basisId (j : Fin 4) : Id := ![80,73,72,71] j
private def expandAt (v : Code) (f : Id → Q33) :=
  add (add (mul (entry v 0) (f (basisId 0))) (mul (entry v 1) (f (basisId 1))))
      (add (mul (entry v 2) (f (basisId 2))) (mul (entry v 3) (f (basisId 3))))
private def fields (t : Fin 4) (v : Code) (l : Fin 4) : Q33 := ![x t v,y t v,z t v,total v] l

set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem frame_columns : (∀ j,(code (basisId j)).den=1) ∧
    (∀ k : Key,∀ j,basisId j∈model k) := by decide +kernel
private theorem material_expansion : ∀ k : Key,∀ i∈material k,∀ l : Fin 4,
    fields (tag k) (code i) l=expandAt (code i) (fun q=>fields (tag k) (code q) l) := by decide +kernel

private def vals (t : Fin 4) (v : Code) : Lift := fun l=>value (fields t v l)
private def axes (t : Fin 4) : Lift →ₗ[ℝ] Lift where
  toFun u:= ![spatialScale*(if t=0 then u 0 else u 0-u 1/2),
               spatialScale*(if t=0 then u 1 else Real.sqrt 3*u 1/2),
               spatialScale*u 2, centerTime t*u 3]
  map_add' := by intro p q;funext j;fin_cases j <;> by_cases h : t=0 <;> simp [h] <;> ring
  map_smul' := by intro s p;funext j;fin_cases j <;> by_cases h : t=0 <;> simp [h] <;> ring

private theorem scaled_read {k : Key} {i : Id} (hi : i∈material k) :
    normalized (placement k i)=((code i).den:ℝ)⁻¹ • axes (tag k) (vals (tag k) (code i)) := by
  have hd : (0:ℝ)<(code i).den := by exact_mod_cast (unit_codes k i hi).1
  have total_pos : 0<value (total (code i)) := by
    have h:=(certified k).2 i hi
    have m : 1≤(code i).mass := by
      by_cases e : i∈model k
      · rw [if_pos e] at h;exact (on_mass h).ge
      · rw [if_neg e] at h;exact (outside_mass h).le
    change 1≤value (total (code i))/(code i).den at m
    have q:=(le_div_iff₀ hd).mp m;linarith
  have ht:=(centerTime_pos (tag k)).ne'
  unfold placement;rw [dif_pos hi]
  funext j
  change Orientation.coord _ j / radius (fromUnit _ _ _ _ _ _) = _
  rw [fromUnit_radius]
  fin_cases j <;> by_cases h : tag k=0 <;>
    simp [Orientation.coord,fromUnit,mult,axes,vals,fields,raw,h] <;>
    field_simp [ht,(centerTime_pos 0).ne',total_pos.ne',hd.ne']

/-- The normalized physical placements are precisely the original homogeneous
linear combinations of the four ordered, actual placed frame points. -/
theorem frame_expansion {k : Key} {i : Id} (hi : i∈material k) :
    normalized (placement k i)=∑ j : Fin 4,coefficient (code i) j • normalized (placement k (basisId j)) := by
  have linear : vals (tag k) (code i)=∑ j : Fin 4,value (entry (code i) j.val) • vals (tag k) (code (basisId j)) := by
    funext l
    have e:=congrArg value (material_expansion k i hi l)
    simpa [Fin.sum_univ_four,vals,expandAt,add_assoc] using e
  have unit (j) : normalized (placement k (basisId j))=axes (tag k) (vals (tag k) (code (basisId j))) := by
    rw [scaled_read ((certified k).1 _ (frame_columns.2 k j)),frame_columns.1];simp
  rw [scaled_read hi,linear,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [map_smul,smul_smul,unit]
  have coef : ((code i).den:ℝ)⁻¹ * value (entry (code i) j.val)=coefficient (code i) j := by
    simp [value,coefficient,entry,div_eq_mul_inv,mul_comm]
  rw [coef]

/-- A prescribed frame match and equality of the material coefficients force
the same physical motion to match each placed point; no linear lift of the
motion is supplied. -/
theorem moved_of_frame {k : Key} {i : Id} (hi : i∈material k) (g : Motion) (q : Point)
    (dst : normalized q=∑ j : Fin 4,coefficient (code i) j • normalized (g.toEquiv (placement k (basisId j)))) :
    g.toEquiv (placement k i)=q := by
  have sum_at (c : Point) (f : Fin 4→Point) (p : Point)
      (eq : normalized p=∑ j : Fin 4,coefficient (code i) j • normalized (f j)) :
      pairing c p = ∑ j : Fin 4,coefficient (code i) j*pairing c (f j) := by
    rw [←observe_unit,eq,map_sum]
    simp only [map_smul,observe_unit,smul_eq_mul]
  let c:=g.toEquiv.symm q
  have gw : g.toEquiv c=q := g.toEquiv.apply_symm_apply _
  have src:=sum_at c _ _ (frame_expansion hi)
  have dest:=sum_at q _ q dst
  have e : pairing q (g.toEquiv (placement k i))=pairing q q := by
    rw [←gw,pairing_motion,src]
    simpa only [←gw,pairing_motion] using dest.symm
  have sq:=congrArg (fun z : ℝ=>z^2) e
  change pairing _ _ ^2=pairing _ _ ^2 at sq
  rw [pairing_sq,pairing_sq,selfCosh] at sq
  have cb:=coordinateBound q (g.toEquiv (placement k i))
  rw [sq] at cb
  have coord {x y : ℝ} (h : (x-y)^2≤0) : y=x := by nlinarith only [h,sq_nonneg (x-y)]
  apply flat_inj;apply Prod.ext <;> first | apply Prod.ext | skip
  all_goals apply coord; dsimp [flat,xyz]; nlinarith only [cb,sq_nonneg (q.val.x-(g.toEquiv (placement k i)).val.x),
    sq_nonneg (q.val.y-(g.toEquiv (placement k i)).val.y),sq_nonneg (q.val.z-(g.toEquiv (placement k i)).val.z)]

end
end SquareHex.E01Mass.Centered
#print axioms SquareHex.E01Mass.Centered.frame_columns
#print axioms SquareHex.E01Mass.Centered.frame_expansion
#print axioms SquareHex.E01Mass.Centered.moved_of_frame
