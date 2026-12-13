import E04AtomicMeasurements
import MixedBatch73M0S04
import LongAtomicIntrinsicRecovery
import MixedAtomicRootSymmetry

namespace SquareHex.MixedMoves.Marked.NativeWalls.E04
open Set Census.Geometry KleinFans Template Internal Canonical PairSearch
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section

abbrev A := registered true T 0 valid
abbrev cells := AtomicPhysical.cells (s:=0) (ok:=valid)
abbrev family := bodyFamily cells
theorem physical : PhysicalTiling (length true) cells :=
  AtomicPhysical.physical_tiling (MixedBatch73M0S04.packets 3) 0 (fun a => ⟨away a,away_ok a⟩)

/-- Every finite table matched to the root by a synchronous relation has at least
66 states, even when the relation has multiple possible root or state images. -/
theorem lower_bound {U M : Type*} [Fintype U] {Y : Table U} {m : Fin 66→M} {n : U→M}
    {b ps} (c : shortChecks T Y m n 0 b ps) : 66 ≤ Fintype.card U := by
  let f (a : Fin 66) := stateWalk Y b (route a)
  have mem (a) : (a,f a)∈ps := by
    have h := AtomicPhysical.observation c c.1 (route a)
    rwa [route_ok] at h
  have read (a) : decode (signature Y (f a) probes)=a :=
    (congrArg decode (AtomicPhysical.same_signature c (mem a) probes).symm).trans (read_ok a)
  have inj : Function.Injective f := fun a b h => (read a).symm.trans ((congrArg (fun k=>decode (signature Y k probes)) h).trans (read b))
  simpa using Fintype.card_le_of_injective f inj

theorem disjoint_e01 (i : Fin 14) (g : GroupOfMotions) :
    push g family ≠ bodyFamily (E01.bodiesAt i) := by
  intro eq
  have old : bodyFamily (E01.bodiesAt i)=nativeFamily i 0 := (E01.literal_family_eq i).trans (manuscript_family i)
  rw [show family=modelFamily T 0 valid from AtomicPhysical.native_family (MixedBatch73M0S04.packets 3),old] at eq
  have atomic := AtomicPhysical.matches_e01_atoms i (representation.motion g) eq
  have cert := (atomic_motion_iff (MixedBatch73M0S04.packets 3) (row_packets i)
    A.rootLabel (representation.motion g) (u:=0)).mp atomic
  obtain ⟨_,_,_,h⟩ := cert
  have bound := lower_bound h
  norm_num at bound

theorem symmetry_iff_return (g : GroupOfMotions) : push g family=family ↔ g∈A.returns :=
  AtomicPhysical.symmetry_iff_return (MixedBatch73M0S04.packets 3) probes
    (fun t h => (read_ok 0).symm.trans ((congrArg decode h).trans (read_ok t))) g

def full : Subgroup GroupOfMotions where
  carrier := {g | push g family=family}
  one_mem' := push_one _
  mul_mem' := by intro g h hg hh; change push (g*h) family=family;rw [push_mul,hh,hg]
  inv_mem' := by
    intro g hg
    change push g⁻¹ family=family
    calc
      _ = push g⁻¹ (push g family) := congrArg (push g⁻¹) hg.symm
      _ = family := by rw [←push_mul,inv_mul_cancel,push_one]

theorem full_eq_returns : full=A.returns := Subgroup.ext symmetry_iff_return

theorem vertex_stabilizer_four :
    Nat.card {h : full // (representation.motion h.val).toEquiv (corner 0 A.rootLabel)=corner 0 A.rootLabel}=4 := by
  rw [full_eq_returns]
  let z := fun a => Batch.readColumn 3 a (MixedBatch73M0S04Cols.cols a)
  let Q := MixedVertex73M0S04.vertexPacket z
  have e := stabilizer_fiber (MixedBatch73M0S04.packets 3) 0 A.rootLabel Q
  exact (Nat.card_congr e).trans ((Nat.card_eq_fintype_card).trans (MixedVertex73M0S04.fiber z))

end
end SquareHex.MixedMoves.Marked.NativeWalls.E04
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.physical
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.lower_bound
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.disjoint_e01
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.symmetry_iff_return
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.vertex_stabilizer_four
