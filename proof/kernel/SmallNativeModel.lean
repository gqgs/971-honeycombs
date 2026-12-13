import NativeReaderClassCount
import SmallMaterialTransfer
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set _root_.Census _root_.Census.Geometry Canonical KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
structure Model where
  size : Nat
  root : Fin size
  T : Table (Fin size)
  mask : Fin size→Bool
  valid : Valid true T
  packet : ∀ a r,Nonempty (Packet true T a r)
  geometry : Evidence T root valid mask
  probe : Probe
  yes : probe.run T mask root=true

abbrev Model.family (X : Model) := groupFamily X.T X.root X.valid X.mask
theorem Model.separates (X Y : Model) (no : ∀ a,X.probe.run Y.T Y.mask a=false) :
    ¬ Census.FullMaps X.family Y.family := by
  rintro ⟨g,eq⟩
  obtain ⟨a,_,c⟩:=X.geometry.forces_check X.packet Y.packet Y.geometry.sym Y.geometry.walls Y.geometry.intrinsic eq
  have h:=X.probe.invariant c
  rw [X.yes,no] at h
  contradiction

theorem Model.outside (X : Model)
    (n1 : ∀ j a,X.probe.run (rowTable j) (ownerBit j) a=false)
    (n2 : ∀ j a,X.probe.run E04.fast (E04.FourWords.color j) a=false)
    (n3 : ∀ j a,X.probe.run (fastRef j) (fastMarks j) a=false)
    (i : Census.Core) : ¬ Census.FullMaps X.family (Census.coreFamily i) := by
  rintro ⟨g,eq⟩
  cases i with
  | inl i =>
    cases i with
    | inl i =>
      let a:=E01.referenceRow i
      have old : E01.sampleFamily i=nativeFamily a 0 :=
        (E01.sample_equal i).trans ((E01.literal_family_eq a).trans (manuscript_family a))
      obtain ⟨b,_,c⟩:=X.geometry.forces_check X.packet (row_packets a) (row_symmetric a)
        (row_supports a 0) (family_recovered (row_packets a) (all_convex_owners a 0)) (eq.trans old)
      have h:=X.probe.invariant c
      rw [X.yes,n1] at h
      contradiction
    | inr j =>
      let Z:=E04.FourWords.realized j
      obtain ⟨b,_,c⟩:=X.geometry.forces_check X.packet E04.WordFour.packets Z.sym Z.support Z.intrinsic eq
      have h:=X.probe.invariant c
      change X.probe.run X.T X.mask X.root=X.probe.run E04.T (E04.FourWords.literal j) b at h
      rw [X.yes,E04.FourWords.binding,E04.table_eq,n2] at h
      contradiction
  | inr j =>
    let Z:=realized j 0
    obtain ⟨b,_,c⟩:=X.geometry.forces_check X.packet (packets j) Z.sym Z.walls Z.intrinsic eq
    have h:=X.probe.invariant c
    rw [X.yes,fastRef_eq,fastMarks_eq,n3] at h
    contradiction
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Model.separates
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Model.outside
