import MixedRankedCenters

/-! Recover the tag from the whole flag of material faces. On a prism,
a basal edge and an axial edge of a square are separated by an additional
vertex chord in the solid. -/
namespace SquareHex.MixedMoves.Canonical.Carriers
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation
open SquareHex.NativeSites SquareHex.RootCodes FreeInventory.Variable.Polygon
open Material KleinFans Template Internal
noncomputable section

private def value (b : Bool) (d : ℤ) := 1+(length b-1)/8*(d:ℝ)
private theorem equal_value (b : Bool) {c d : ℤ} : value b c=value b d ↔ c=d := by
  constructor
  · intro h
    have nz := ne_of_gt (div_pos (sub_pos.mpr (edge_positive b)) (by norm_num : (0:ℝ)<8))
    exact_mod_cast (mul_left_cancel₀ nz (add_left_cancel (show (1:ℝ)+_=1+_ from h)))
  · rintro rfl; rfl

private theorem distance (b : Bool) (x : Frame) {i j : I4} (u : Idx x.1 i) (v : Idx x.1 j) :
    pairing (vertex b x i u) (vertex b x j v)=value b (distCode (shape x.1) u.val v.val) := by
  change pairing ((representation.motion x.2).toEquiv _) ((representation.motion x.2).toEquiv _)=_
  rw [pairing_motion]; exact prototype_metric (edge_positive b) _ _ _

private def basal (b : Bool) (V : I4→Finset Point) := ∃ p∈V 0,∃ q∈V 1,∃ z∈V 3,
  pairing p q=value b 8 ∧ pairing p z=value b 8 ∧ pairing q z=value b 24
private def pattern (t : I4) := ∃ p : Idx t 0,∃ q : Idx t 1,∃ z : Idx t 3,
  distCode (shape t) p.val q.val=8 ∧ distCode (shape t) p.val z.val=8 ∧ distCode (shape t) q.val z.val=24

private theorem read_basal (b : Bool) (x : Frame) : basal b (vertices b x) ↔ pattern x.1 := by
  have mem (r : I4) (z : Point) : z∈vertices b x r ↔ z∈range (vertex b x r) := Set.ext_iff.mp (members b x r) z
  constructor
  · rintro ⟨p,hp,q,hq,z,hz,a,d,e⟩
    obtain ⟨u,rfl⟩ := (mem 0 p).mp hp
    obtain ⟨v,rfl⟩ := (mem 1 q).mp hq
    obtain ⟨w,rfl⟩ := (mem 3 z).mp hz
    exact ⟨u,v,w,(equal_value b).mp ((distance b x u v).symm.trans a),
      (equal_value b).mp ((distance b x u w).symm.trans d),(equal_value b).mp ((distance b x v w).symm.trans e)⟩
  · rintro ⟨p,q,z,a,d,e⟩
    refine ⟨_,(mem 0 _).mpr (mem_range_self p),_,(mem 1 _).mpr (mem_range_self q),
      _,(mem 3 _).mpr (mem_range_self z),?_,?_,?_⟩ <;> rw [distance] <;> first | rw [a] | rw [d] | rw [e]

theorem tag_from_faces {b : Bool} {x y : Frame} (all : ∀ i,face b x i=face b y i) : x.1=y.1 := by
  classical
  have equal : vertices b x=vertices b y := funext fun i=>sites_of_face_eq (all i)
  have counts (i) : (codes x.1 i).card=(codes y.1 i).card := by rw [←number b x,←number b y,equal]
  have bend : pattern x.1 ↔ pattern y.1 := (read_basal b x).symm.trans (equal ▸ read_basal b y)
  have checked : ∀ t u : I4,(codes t 3).card=(codes u 3).card → (codes t 2).card=(codes u 2).card →
      (pattern t ↔ pattern u) → t=u := by
    intro t u; unfold pattern; fin_cases t <;> fin_cases u <;> decide +revert
  exact checked _ _ (counts 3) (counts 2) bend

end
end SquareHex.MixedMoves.Canonical.Carriers
#print axioms SquareHex.MixedMoves.Canonical.Carriers.tag_from_faces
