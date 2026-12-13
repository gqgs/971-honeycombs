import NativeRetainedRigidity

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal SquareHex.KleinNearest
open Canonical.ConvexRegions.EndpointMarks SquareHex.EndpointOrbits
noncomputable section
set_option maxRecDepth 65536

theorem pack_small (bs : List Bool) : pack bs<2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [pack,Nat.bit,pow_succ] <;> omega

theorem bounded_ext {n : Nat} (T : Table (Fin n)) {u v : Nat}
    (hu : u<2^(leaders (facetEdges T)).length) (hv : v<2^(leaders (facetEdges T)).length)
    (eq : ∀ a,erased T u a=erased T v a) : u=v := by
  apply Nat.eq_of_testBit_eq
  intro i
  let es := facetEdges T
  by_cases hi : i<(leaders es).length
  · let a := (leaders es)[i]
    have mem : a∈leaders es := List.getElem_mem _
    have fixed : key es a=a := of_decide_eq_true (List.mem_filter.mp mem).2
    have nd : (leaders es).Nodup := (List.nodup_finRange n).filter _
    have atI : facetNumber T a=i := by
      change (leaders es).idxOf (key es a)=i
      rw [fixed]
      exact List.idxOf_getElem nd i hi
    simpa only [erased,atI] using eq a
  · have le : (leaders es).length ≤ i := Nat.le_of_not_gt hi
    have bound : 2^(leaders es).length≤2^i := Nat.pow_le_pow_right (by decide) le
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hu bound)).trans (Nat.testBit_lt_two_pow (lt_of_lt_of_le hv bound)).symm

theorem realization_of_map {n : Nat} {T : Table (Fin n)} (k : Fin 2) {f : Fin n→Fin 66}
    (ok : Preserves T (table k) f) (inv : ∀ a r,T.next (T.next a r) r=a) (s : Fin n) :
    let w:=pulledWord T (table k) (targetWord k) f
    ∃ v : Valid true T,PhysicalTiling (length true) (region (s:=s) (ok:=v) (erased T w)) ∧
      ProperMaps (familyAt k 0) (groupFamily T s v (erased T w)) ∧
      allRecovered (groupFamily T s v (erased T w))=modelFamily (table k) (f s) (valid k) := by
  intro w
  let raw := pullReader ok (targetWord k)
  let R : Reader T (table k) (erased T w) (mark k) :=
    ⟨f,fun a=>Prod.ext (ok.1 a) ((congrArg Prod.snd (raw.obs a)).trans (congrFun (target_bits k) (f a)).symm),ok.2⟩
  have rr : R.read=f := rfl
  let v:=E01.ReaderFamilies.valid_of_reader R (valid k) inv
  refine ⟨v,reader_physical R s v (valid k) (realized k _).physical,?_,?_⟩
  · apply proper_of_fix (turn_fixes k)
    exact reader_align R s 0 v (valid k) ⟨_,route_ok k _⟩
  · rw [reader_root_family R s v (valid k),←rr]
    exact (realized k _).intrinsic

namespace Header
variable {n : Nat} (H : Header n)

def works (z : Fin n→Fin n) (k : Fin 2) : Bool :=
  (List.finRange n).all fun a=>decide (H.read (z a)=H.zeroImage k a)

theorem works_iff (z k) : H.works z k=true ↔ H.Compatible z k := by
  refine ⟨fun h a=>of_decide_eq_true (List.all_eq_true.mp h a (List.mem_finRange _)),fun h=>?_⟩
  exact List.all_eq_true.mpr (fun a _=>decide_eq_true (h a))

theorem bounded_reader_unique (s : H.Shared) {z k}
    (unique : ∀ f,Retains (H.source id) (fastRef k) f → f=H.read)
    (c : H.Compatible z k) :
    ∃! w,w<2^(leaders (facetEdges (H.source z))).length ∧
      Nonempty (Reader (H.source z) (table k) (erased (H.source z) w) (mark k)) := by
  let w:=pulledWord (H.source z) (table k) (targetWord k) H.read
  let raw:=pullReader (H.map_of_compatible s c) (targetWord k)
  have small : w<2^(leaders (facetEdges (H.source z))).length := by
    simpa only [w,pulledWord,word,List.length_map] using pack_small ((leaders (facetEdges (H.source z))).map (fun a=>erased (table k) (targetWord k) (H.read a)))
  refine ⟨w,⟨small,?_⟩,?_⟩
  · rw [target_bits];exact ⟨raw⟩
  · rintro u ⟨hu,⟨R⟩⟩
    have rel : Retains (H.source id) (fastRef k) R.read := by
      rw [←fastRef_eq]
      refine ⟨fun a=>congrArg Prod.fst (R.obs a),fun a r=>?_⟩
      fin_cases r
      · exact R.step a 1
      · exact R.step a 2
      · exact R.step a 3
    apply bounded_ext _ hu small
    intro a
    have left:=congrArg Prod.snd (R.obs a)
    have right:=congrArg Prod.snd (raw.obs a)
    change erased (H.source z) u a=mark k (R.read a) at left
    change erased (H.source z) w a=erased (table k) (targetWord k) (H.read a) at right
    rw [unique _ rel] at left
    exact left.trans ((congrFun (target_bits k) _).trans right.symm)
end Header
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.realization_of_map
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Header.bounded_reader_unique
