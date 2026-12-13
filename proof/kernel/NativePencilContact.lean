import NativeExteriorPolygons

/-! Common boundary witnesses for the intrinsic mirrors of an arbitrary native cell. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section
variable {I : Type*} [Finite I] (C : CellData I)

/-- Two affine walls through any point of the body have a simultaneous
physical contact on a measured native facet. Their two equations in three
coordinates leave a noncompact affine subspace. -/
theorem affine_pencil_contact {p : Point} (inside : flat p∈nativeBody C) (a b : Triple →ᵃ[ℝ] ℝ)
    (az : a (flat p)=0) (bz : b (flat p)=0) :
    ∃ i : I, ∃ z : Point, z∈facets C.rows i ∧ a (flat z)=0 ∧ b (flat z)=0 := by
  classical
  let L := a.linear.prod b.linear
  let K := LinearMap.ker L
  have nz : K≠⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_prod])
  letI : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr nz
  let m : K →ᵃ[ℝ] Triple := AffineMap.const ℝ K (flat p) + K.subtype.toAffineMap
  have emb : Topology.IsClosedEmbedding m := by
    have closed : IsClosed (K : Set Triple) :=
      isClosed_eq L.continuous_of_finiteDimensional continuous_const
    exact (Homeomorph.addLeft (flat p)).isClosedEmbedding.comp closed.isClosedEmbedding_subtypeVal
  have coord (k : K) : m k=k.val +ᵥ flat p := add_comm _ _
  have zeros (k : K) : a (m k)=0 ∧ b (m k)=0 := by
    have eq : (a.linear k.val,b.linear k.val)=(0,0) := k.property
    rw [coord,AffineMap.map_vadd,AffineMap.map_vadd]
    simp [az,bz,(Prod.mk.inj eq).1,(Prod.mk.inj eq).2]
  let D := m ⁻¹' nativeBody C
  have compact : IsCompact D := emb.isCompact_preimage C.compact
  by_contra! no
  have strict (k : K) (hk : k∈D) (i : I) : affineRow (C.rows i) (m k)<0 := by
    have mem : m k∈nativeBody C := hk
    apply (mem i).lt_of_ne
    intro hit
    let z := kleinEquiv.symm ⟨m k,C.inBall mem⟩
    exact no i z ⟨mem,hit⟩ (zeros k).1 (zeros k).2
  have eq : D=⋂ i, {k | affineRow (C.rows i) (m k)<0} := by
    ext k
    exact ⟨fun h => mem_iInter.mpr (strict k h),fun h i => (mem_iInter.mp h i).le⟩
  have op : IsOpen D := eq ▸ isOpen_iInter_of_finite (fun i =>
    isOpen_lt ((affineRow (C.rows i)).continuous_of_finiteDimensional.comp
      m.continuous_of_finiteDimensional) continuous_const)
  have all := (show IsClopen D from ⟨compact.isClosed,op⟩).eq_univ
    (show D.Nonempty from ⟨0,by simpa [D,m] using inside⟩)
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace K)
    (isCompact_univ_iff.mp (all ▸ compact))

theorem common_wall_contact {p : Point} (inside : flat p∈nativeBody C) (u v : Walls C)
    (hu : probe C u p=0) (hv : probe C v p=0) :
    ∃ i : I, ∃ z : Point, z∈facets C.rows i ∧ probe C u z=0 ∧ probe C v z=0 := by
  obtain ⟨i,z,f,h,k⟩ := affine_pencil_contact C inside (wallForm C u) (wallForm C v)
    (by simp [wall_measure,hu]) (by simp [wall_measure,hv])
  rw [wall_measure,neg_eq_zero,mul_eq_zero] at h k
  exact ⟨i,z,f,h.resolve_right (radius_pos _).ne',k.resolve_right (radius_pos _).ne'⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.common_wall_contact
