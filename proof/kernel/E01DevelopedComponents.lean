import E01LegacySelectors
import MaterialE01R00W0
import MaterialE01R01W0
import MaterialE01R01W8
import MaterialE01R01W256
import MaterialE01R02W0
import MaterialE01R03W0
import MaterialE01R04W0
import MaterialE01R04W8
import MaterialE01R04W1024
import MaterialE01R05W0
import MaterialE01R05W8
import MaterialE01R05W256
import MaterialE01R06W0
import MaterialE01R07W0
namespace SquareHex.MixedMoves.Marked.NativeWalls.E01
open Set Census Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Canonical.Wedges.Spokes
open Canonical.ConvexRegions.EndpointMarks Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 300000
noncomputable section
theorem original_components (i : Fin 14) (x : FlagLabel (presentations i).table 0 (presentations i).valid) :
    {y | cluster (erased (presentations i).table (presentations i).word) x y}.Finite ∧
    IsCompact (groupedBody (erased (presentations i).table (presentations i).word) x) := by
  fin_cases i
  · change {y | cluster (erased DevelopedE01R00W0.T 0) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R00W0.T 0) x)
    rw [show erased DevelopedE01R00W0.T 0=DevelopedE01R00W0.mark from funext (fun a=>(DevelopedE01R00W0.marked_word a).symm)]
    exact ⟨MaterialE01R00W0.actual_finite 0 x,(MaterialE01R00W0.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R01W0.T 0) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R01W0.T 0) x)
    rw [show erased DevelopedE01R01W0.T 0=DevelopedE01R01W0.mark from funext (fun a=>(DevelopedE01R01W0.marked_word a).symm)]
    exact ⟨MaterialE01R01W0.actual_finite 0 x,(MaterialE01R01W0.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R01W8.T 8) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R01W8.T 8) x)
    rw [show erased DevelopedE01R01W8.T 8=DevelopedE01R01W8.mark from funext (fun a=>(DevelopedE01R01W8.marked_word a).symm)]
    exact ⟨MaterialE01R01W8.actual_finite 0 x,(MaterialE01R01W8.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R01W256.T 256) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R01W256.T 256) x)
    rw [show erased DevelopedE01R01W256.T 256=DevelopedE01R01W256.mark from funext (fun a=>(DevelopedE01R01W256.marked_word a).symm)]
    exact ⟨MaterialE01R01W256.actual_finite 0 x,(MaterialE01R01W256.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R02W0.T 0) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R02W0.T 0) x)
    rw [show erased DevelopedE01R02W0.T 0=DevelopedE01R02W0.mark from funext (fun a=>(DevelopedE01R02W0.marked_word a).symm)]
    exact ⟨MaterialE01R02W0.actual_finite 0 x,(MaterialE01R02W0.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R03W0.T 0) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R03W0.T 0) x)
    rw [show erased DevelopedE01R03W0.T 0=DevelopedE01R03W0.mark from funext (fun a=>(DevelopedE01R03W0.marked_word a).symm)]
    exact ⟨MaterialE01R03W0.actual_finite 0 x,(MaterialE01R03W0.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R04W0.T 0) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R04W0.T 0) x)
    rw [show erased DevelopedE01R04W0.T 0=DevelopedE01R04W0.mark from funext (fun a=>(DevelopedE01R04W0.marked_word a).symm)]
    exact ⟨MaterialE01R04W0.actual_finite 0 x,(MaterialE01R04W0.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R04W8.T 8) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R04W8.T 8) x)
    rw [show erased DevelopedE01R04W8.T 8=DevelopedE01R04W8.mark from funext (fun a=>(DevelopedE01R04W8.marked_word a).symm)]
    exact ⟨MaterialE01R04W8.actual_finite 0 x,(MaterialE01R04W8.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R04W1024.T 1024) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R04W1024.T 1024) x)
    rw [show erased DevelopedE01R04W1024.T 1024=DevelopedE01R04W1024.mark from funext (fun a=>(DevelopedE01R04W1024.marked_word a).symm)]
    exact ⟨MaterialE01R04W1024.actual_finite 0 x,(MaterialE01R04W1024.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R05W0.T 0) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R05W0.T 0) x)
    rw [show erased DevelopedE01R05W0.T 0=DevelopedE01R05W0.mark from funext (fun a=>(DevelopedE01R05W0.marked_word a).symm)]
    exact ⟨MaterialE01R05W0.actual_finite 0 x,(MaterialE01R05W0.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R05W8.T 8) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R05W8.T 8) x)
    rw [show erased DevelopedE01R05W8.T 8=DevelopedE01R05W8.mark from funext (fun a=>(DevelopedE01R05W8.marked_word a).symm)]
    exact ⟨MaterialE01R05W8.actual_finite 0 x,(MaterialE01R05W8.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R05W256.T 256) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R05W256.T 256) x)
    rw [show erased DevelopedE01R05W256.T 256=DevelopedE01R05W256.mark from funext (fun a=>(DevelopedE01R05W256.marked_word a).symm)]
    exact ⟨MaterialE01R05W256.actual_finite 0 x,(MaterialE01R05W256.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R06W0.T 0) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R06W0.T 0) x)
    rw [show erased DevelopedE01R06W0.T 0=DevelopedE01R06W0.mark from funext (fun a=>(DevelopedE01R06W0.marked_word a).symm)]
    exact ⟨MaterialE01R06W0.actual_finite 0 x,(MaterialE01R06W0.compact_convex 0 x).1⟩
  · change {y | cluster (erased DevelopedE01R07W0.T 0) x y}.Finite ∧ IsCompact (groupedBody (erased DevelopedE01R07W0.T 0) x)
    rw [show erased DevelopedE01R07W0.T 0=DevelopedE01R07W0.mark from funext (fun a=>(DevelopedE01R07W0.marked_word a).symm)]
    exact ⟨MaterialE01R07W0.actual_finite 0 x,(MaterialE01R07W0.compact_convex 0 x).1⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.original_components
