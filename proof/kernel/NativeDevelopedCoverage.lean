import NativeDevelopedMaterialCloud
import Mathlib.Topology.Compactness.LocallyFinite

namespace SquareHex.MixedMoves.Marked.NativeWalls
open Set Topology Census Census.Projective Census.Geometry Census.Geometry.Orientation Census.PieceGluing
open SquareHex.NativeSites FreeInventory.Variable.Polygon KleinFans Template Internal
set_option autoImplicit false
set_option maxHeartbeats 60000
noncomputable section
variable {S : Type*} [Finite S] {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
local notation "A" => registered b T s ok
local notation "D" => SquareHex.Lift.Record.placed A representation (chambers b T)

def region (m : S→Bool) (x : FlagLabel T s ok) := flat '' groupedBody m x

omit [Finite S] in
private theorem xyz_chamber (y : FlagLabel T s ok) : flat '' D y=cut (atLabel y).ray := by
  rw [show D y=flat ⁻¹' cut (atLabel y).ray from Set.ext (domain_label y)]
  exact (atLabel y).flat_body

omit [Finite S] in
theorem contains_cut (m : S→Bool) {x y : FlagLabel T s ok} (h : cluster m x y) :
    cut (atLabel y).ray⊆region m x := by
  rw [←xyz_chamber];exact image_mono (fun _ mem=>⟨y,h,mem⟩)

omit [Finite S] in
theorem region_full (m : S→Bool) (x : FlagLabel T s ok) : (interior (region m x)).Nonempty :=
  (atLabel x).full.mono (interior_mono (contains_cut (x:=x) m .refl))

omit [Finite S] in
theorem region_in_ball (m : S→Bool) (x : FlagLabel T s ok) : region m x⊆ball := by
  rintro _ ⟨p,_,rfl⟩;exact (kleinEquiv p).property

theorem physical_cover (packets : ∀ a r,Nonempty (Packet b T a r)) (m : S→Bool) (p : Point) :
    ∃ x : FlagLabel T s ok,flat p∈region m x := by
  obtain ⟨z,h⟩:=(whole_space b T s ok packets).surjective p
  induction z using Quot.inductionOn with
  | _ a=>exact ⟨a.1,p,⟨a.1,.refl,h ▸ a.2.property⟩,rfl⟩

theorem same_region (packets : ∀ a r,Nonempty (Packet b T a r)) {m : S→Bool}
    (sym : erasedSymmetric (V:=T) m) {x y : FlagLabel T s ok} (h : cluster m x y) :
    region m x=region m y := by
  have common:=(common_iff_cluster packets m sym x y).mpr h
  obtain ⟨a,xa,ya⟩:=common
  have rev:=(common_iff_cluster packets m sym y x).mp ⟨a,ya,xa⟩
  apply congrArg (fun K : Set Point=>flat '' K)
  exact Set.ext (fun p=>⟨fun ⟨t,path,hp⟩=>⟨t,rev.trans path,hp⟩,fun ⟨t,path,hp⟩=>⟨t,h.trans path,hp⟩⟩)

theorem physical_local_finiteness (packets : ∀ a r,Nonempty (Packet b T a r)) {m : S→Bool}
    (sym : erasedSymmetric (V:=T) m) (K : Set Triple) (compact : IsCompact K) (inside : K⊆ball) :
    {U : Set Triple | U∈range (region (T:=T) (s:=s) (ok:=ok) m) ∧ (U∩K).Nonempty}.Finite := by
  have emb : Topology.IsEmbedding flat := Topology.IsEmbedding.subtypeVal.comp coordinateHomeomorph.isEmbedding
  have kr : K⊆range flat := by
    intro v hv;exact ⟨kleinEquiv.symm ⟨v,inside hv⟩,congrArg Subtype.val (kleinEquiv.apply_symm_apply _)⟩
  have kc := (emb.isInducing.isCompact_preimage_iff kr).mpr compact
  have closed (y : FlagLabel T s ok) : IsClosed (D y) := by
    rw [show D y=flat ⁻¹' cut (atLabel y).ray from Set.ext (domain_label y)]
    exact (atLabel y).compact_body.isClosed
  have stars (x : FlagLabel T s ok) (p : Point) (hp : p∈D x) : Nonempty (SquareHex.Development.Star D (A).adj x p) := by
    obtain ⟨r,off⟩:=no_common (atLabel x) (flat p)
    obtain ⟨Q⟩:=packets x.val.1 r
    exact packet_star x Q p hp off
  have lf := SquareHex.Development.physical_locally_finite D (A).adj (A).finite_adj closed stars (whole_space b T s ok packets).bijective
  apply ((lf.finite_nonempty_inter_compact kc).image (region m)).subset
  rintro _ ⟨⟨x,rfl⟩,p,⟨z,⟨y,path,hy⟩,rfl⟩,hz⟩
  exact ⟨y,⟨z,hy,hz⟩,(same_region packets sym path).symm⟩

end
end SquareHex.MixedMoves.Marked.NativeWalls
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.physical_cover
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.same_region
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.physical_local_finiteness
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.region_full
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.region_in_ball
