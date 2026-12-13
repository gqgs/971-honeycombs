import MixedAtomicPhysicalTiling
namespace SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical
open Set Census.Geometry Internal KleinFans SquareHex.KleinNearest
open SquareHex.E01Mass SquareHex.E01Mass.Centered SquareHex.E01Mass.Centered.Seams
open private calibrated_model from E01GroupedRecovery
noncomputable section

private theorem placed {V : Set Point} (fin : V.Finite) (cv : corners (body V)=V)
    (one : recovered (body V)={body V}) (g : Motion) :
    corners (body (g.toEquiv '' V)) = g.toEquiv '' V ∧
    recovered (body (g.toEquiv '' V)) = {body (g.toEquiv '' V)} := by
  have fc : (corners (body V)).Finite := by rw [cv]; exact fin
  rw [←body_image g fin,←corners_image,←recovered_image _ _ fc,cv,one,image_singleton]
  exact ⟨rfl,rfl⟩

theorem prototype (t : I4) :
    corners (body (modelPoints true t))=modelPoints true t ∧
      recovered (body (modelPoints true t))={body (modelPoints true t)} := by
  let key : I4 → Key := ![0,1,7,13]
  have id : tag (key t)=t := by fin_cases t <;> rfl
  let k:=key t
  have f : (proto k).Finite := (Set.toFinite {v : Id | v∈model k}).image _
  have ok:=placed f (corners_subcloud (model_sub k)) (recovered_atom k) (calibration k)
  rwa [calibrated_model,show tag k=t from id] at ok

theorem atom_recovered {S : Type*} {T : Table S} {s} {ok : Valid true T} (x : FlagLabel T s ok) :
    corners (modeledBody x)=modeledSites x ∧ recovered (modeledBody x)={modeledBody x} :=
  placed (model_points_finite true _) (prototype _).1 (prototype _).2 (representation.motion x.val.2)

theorem intrinsic_family {S : Type*} {T : Table S} {s} {ok : Valid true T} :
    allRecovered (modelFamily T s ok) = modelFamily T s ok := by
  ext A;constructor
  · intro h
    obtain ⟨_,⟨x,rfl⟩,one⟩ := mem_iUnion₂.mp h
    rw [(atom_recovered x).2] at one
    exact one ▸ mem_range_self x
  · rintro ⟨x,rfl⟩
    exact mem_iUnion₂.mpr ⟨_,mem_range_self x,(atom_recovered x).2.symm ▸ mem_singleton _⟩

/-- An unmarked native congruence to an E01 family carries the entire
atomic system, since both sides have intrinsic nearest-site recovery. -/
theorem matches_e01_atoms {S : Type*} {T : Table S} {s} {ok : Valid true T} (i : Fin 14)
    (g : Motion) (h : (fun B : Set Point => g.toEquiv '' B) '' modelFamily T s ok=nativeFamily i 0) :
    (fun B : Set Point => g.toEquiv '' B) '' modelFamily T s ok=atomFamily i 0 := by
  calc
    _ = (fun B : Set Point => g.toEquiv '' B) '' allRecovered (modelFamily T s ok) := by rw [intrinsic_family]
    _ = allRecovered (nativeFamily i 0) := by
      rw [all_recovered_image g _ ?_,h]
      rintro K ⟨x,rfl⟩
      rw [(atom_recovered x).1]
      exact (model_points_finite true _).image _
    _ = _ := family_recovered (row_packets i) (all_convex_owners i 0)
end
end SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical.prototype
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical.atom_recovered
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical.intrinsic_family
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical.matches_e01_atoms
