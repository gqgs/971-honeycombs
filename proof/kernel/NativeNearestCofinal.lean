import NativeKleinNearestRecovery

namespace SquareHex.KleinNearest
open Set Census.Geometry SquareHex.LiftedSupport
open private height supports_nearest from NativeKleinNearestRecovery
noncomputable section

/-- A covering by nearest-site hulls forces every nearest set (of any
dimension) into one of the listed nearest sets. No interior premise. -/
theorem nearest_cofinal {I : Type*} {S : Set Point} (fin : S.Finite) (ne : S.Nonempty) (center : I → Point)
    (cover : convexHull ℝ (flat '' S) ⊆ ⋃ i,convexHull ℝ (flat '' nearest S (center i))) (c : Point) :
    ∃ i,nearest S c⊆nearest S (center i) := by
  classical
  choose f good eq using supports_nearest fin ne
  have cover' : convexHull ℝ (flat '' S) ⊆ ⋃ i,cell (flat '' S) height (f (center i)) := by
    simpa only [cell,eq] using cover
  have hit : (contact (flat '' S) height (f c)).Nonempty := by
    rw [eq]
    obtain ⟨v,mem,least⟩:=fin.toFinset.exists_min_image (Orientation.pairing c) (fin.toFinset_nonempty.mpr ne)
    exact ⟨flat v,v,⟨fin.mem_toFinset.mp mem,fun z hz=>least _ (fin.mem_toFinset.mpr hz)⟩,rfl⟩
  obtain ⟨i,inc⟩:=contact_cofinal (fin.image flat) (fun i=>f (center i)) (fun i=>good _) cover' (good c) hit
  rw [eq,eq] at inc
  exact ⟨i,(image_subset_image_iff flat_inj).mp inc⟩

end
end SquareHex.KleinNearest
#print axioms SquareHex.KleinNearest.nearest_cofinal
