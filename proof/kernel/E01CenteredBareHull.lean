import E01CenteredObserver
namespace SquareHex.E01Mass.Centered
open Set SquareHex.KleinNearest Census.Geometry
noncomputable section

private theorem ball_convex : Convex ℝ (range flat) := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b ha hb ab
  by_cases z : a=0
  · subst a;have b1 : b=1 := by linarith
    simp [b1]
  let x:=flat p;let y:=flat q
  let u:=a • x+b • y
  have jensen (v w : ℝ) : (a*v+b*w)^2≤a*v^2+b*w^2 := by
    have id : a*v^2+b*w^2-(a*v+b*w)^2=a*b*(v-w)^2 := by
      rw [show b=1-a by linarith];ring
    linarith only [id,mul_nonneg (mul_nonneg ha hb) (sq_nonneg (v-w))]
  have hp : 7*(x.1^2+x.2.1^2+x.2.2^2)<1 := by simpa [x,flat,xyz,V.dot,pow_two] using p.property
  have hq : 7*(y.1^2+y.2.1^2+y.2.2^2)<1 := by simpa [y,flat,xyz,V.dot,pow_two] using q.property
  have hp':=mul_lt_mul_of_pos_left hp (lt_of_le_of_ne ha (Ne.symm z))
  have hq':=mul_le_mul_of_nonneg_left hq.le hb
  have bound : 7*(vec u).dot (vec u)<1 := by
    change 7*((a*x.1+b*y.1)*(a*x.1+b*y.1)+(a*x.2.1+b*y.2.1)*(a*x.2.1+b*y.2.1)+
      (a*x.2.2+b*y.2.2)*(a*x.2.2+b*y.2.2))<1
    linarith only [jensen x.1 y.1,jensen x.2.1 y.2.1,jensen x.2.2 y.2.2,hp',hq',ab]
  exact ⟨⟨vec u,bound⟩,rfl⟩

theorem flat_body (S : Set Point) : flat '' body S=convexHull ℝ (flat '' S) := by
  rw [body,image_preimage_eq_inter_range,inter_eq_left]
  exact convexHull_min (image_subset_range _ _) ball_convex

/-- The bare body recovers the entire unlabeled point set, including when the
input list only bounds the true corners from above. -/
theorem corners_subcloud {k : Key} {S : Set Point} (cap : S⊆cloud k) :
    corners (body S)=S := by
  ext x
  change flat x∈(flat '' body S).extremePoints ℝ ↔ x∈S
  rw [flat_body,cloud_extremes cap]
  exact flat_inj.mem_set_image

/-- Every centered E01 prototype in every admissible intermediate subcloud
is intrinsically recoverable as a whole convex body from the unmarked hull. -/
theorem recovered_subcloud {k : Key} {S : Set Point} (base : proto k⊆S) (cap : S⊆cloud k) :
    body (proto k)∈recovered (body S) := by
  unfold recovered;rw [corners_subcloud cap]
  exact mem_image_of_mem _ (maximal_subcloud base cap)

theorem recovered_atom (k : Key) : recovered (body (proto k))={body (proto k)} := by
  apply Subset.antisymm
  · rintro _ ⟨A,h,rfl⟩
    rw [corners_subcloud (model_sub k)] at h
    obtain ⟨⟨c,rfl⟩,maximal⟩:=h
    have e:=nearest_subcloud (Subset.rfl (s:=proto k)) (model_sub k)
    have incl : nearest (proto k) c⊆proto k := fun _ hx=>hx.1
    have rev:=maximal origin (e.symm ▸ incl)
    rw [e] at rev
    exact congrArg body (incl.antisymm rev)
  · exact singleton_subset_iff.mpr (recovered_subcloud (Subset.rfl (s:=proto k)) (model_sub k))

/-- Applies to a developed cell once its bare body and constituent prototype
have been compared to a single moved centered chart. Extra sites in the
material list may be discarded. The result uses the very same ambient motion. -/
theorem moved_subcloud {k : Key} {S : Set Point} (base : proto k⊆S) (cap : S⊆cloud k) (g : Motion) :
    g.toEquiv '' body (proto k)∈recovered (g.toEquiv '' body S) := by
  have fs : (cloud k).Finite := (Set.toFinite {i : Id | i∈material k}).image _
  have finite : (corners (body S)).Finite := by rw [corners_subcloud cap];exact fs.subset cap
  rw [←recovered_image g _ finite]
  exact mem_image_of_mem _ (recovered_subcloud base cap)

end
end SquareHex.E01Mass.Centered
#print axioms SquareHex.E01Mass.Centered.corners_subcloud
#print axioms SquareHex.E01Mass.Centered.recovered_subcloud
#print axioms SquareHex.E01Mass.Centered.recovered_atom
#print axioms SquareHex.E01Mass.Centered.moved_subcloud
