import E01LanguageReadings
import E01FamilyTransport

namespace SquareHex.E01Mass.Centered.Seams.Language
open Set Census.Geometry SquareHex.MixedMoves SquareHex.MixedMoves.Marked SquareHex.MixedMoves.Internal
open SquareHex.MixedMoves.Template SquareHex.KleinNearest
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

abbrev Compatible (w v : Fin 14) (a b : Fin 44) :=
  shortChecks (rowTable w) (rowTable v) (ownerBit w) (ownerBit v) a b

private theorem walk_fold (w : Fin 14) (a : Fin 44) (rs : List (Fin 4)) :
    fold w (stateWalk w a rs)=qwalk (fold w a) rs := by
  induction rs generalizing a with
  | nil=>rfl
  | cons r rs ih=>
    change fold w (stateWalk w (next w a r) rs)=qwalk (turn (fold w a) r) rs
    rw [ih,(reads w a).2.2]

/-- Any synchronous relation accepted by the original flag API preserves
every finite observation, and hence the certified unrooted E01 label. -/
theorem compatible_label {w v a b ps} (h : Compatible w v a b ps) : label w=label v := by
  have obs {i j} (inside : (i,j)∈ps) : observe w i=observe v j := by
    obtain ⟨data,_⟩:=h.2 _ inside
    exact congrArg (fun z : Fin 4 × Bool=>2*z.1.val+z.2.toNat) data
  have onward (rs : List (Fin 4)) {i j} (inside : (i,j)∈ps) :
      (stateWalk w i rs,stateWalk v j rs)∈ps := by
    induction rs generalizing i j with
    | nil=>exact inside
    | cons r _ ih=>exact ih ((h.2 _ inside).2 r)
  have readings (rs : List (Fin 4)) : color (qwalk (fold w a) rs)=color (qwalk (fold v b) rs) := by
    rw [←walk_fold,←walk_fold,(reads ..).1,(reads ..).1]
    exact obs (onward rs h.1)
  have fp : fingerprint (fold w a)=fingerprint (fold v b) := by
    unfold fingerprint
    generalize probes=rs
    induction rs with
    | nil=>rfl
    | cons r _ ih=>simp only [List.foldr_cons,readings r,ih]
  exact (reads w a).2.1.symm.trans ((recognize _).symm.trans
    ((congrArg readClass fp).trans ((recognize _).trans (reads v b).2.1)))

private theorem unpack (s t : Fin 4) (b c : Bool) (h : 2*s.val+b.toNat=2*t.val+c.toNat) :
    (s,b)=(t,c) := by
  cases b <;> cases c <;> simp_all [Fin.ext_iff] <;> omega

theorem compatible_of_fold {w v a b} (h : fold w a=fold v b) : ∃ ps,Compatible w v a b ps := by
  let ps:Finset (Fin 44 × Fin 44):=Finset.univ.filter (fun z=>fold w z.1=fold v z.2)
  refine ⟨ps,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
  rintro ⟨i,j⟩ member
  have eq:= (Finset.mem_filter.mp member).2
  have data : observe w i=observe v j :=
    (reads w i).1.symm.trans ((congrArg color eq).trans (reads v j).1)
  refine ⟨unpack _ _ _ _ data,?_⟩
  intro r
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((reads w i).2.2 r).trans
    ((congrArg (fun z=>turn z r) eq).trans ((reads v j).2.2 r).symm)⟩

private def walkFlag {w s} (x : OldFlag w s) (rs : List (Fin 4)) : OldFlag w s :=
  rs.foldl (registered true (rowTable w) s (row_valid w)).cross x

private theorem walk_state {w s} (x : OldFlag w s) (rs : List (Fin 4)) :
    (walkFlag x rs).val.1=stateWalk w x.val.1 rs := by
  induction rs generalizing x with
  | nil=>rfl
  | cons r rs ih=>exact ih ((registered true (rowTable w) s (row_valid w)).cross x r)

def NativeEquivalent (w v : Fin 14) : Prop :=
  ∃ g : Motion,(fun B : Set Point=>g.toEquiv '' B) '' nativeFamily w 0=nativeFamily v 0

theorem equivalent_of_label {w v} (pw : Packets w) (pv : Packets v) (same : label w=label v) :
    NativeEquivalent w v := by
  let x:OldFlag w 0:=(registered true (rowTable w) 0 (row_valid w)).rootLabel
  let y:OldFlag v 0:=walkFlag (registered true (rowTable v) 0 (row_valid v)).rootLabel (route w v)
  have matchRoot : fold w x.val.1=fold v y.val.1 := by
    change fold w 0=fold v (walkFlag _ _).val.1
    rw [walk_state];exact rooted w v same
  obtain ⟨ps,accepted⟩:=compatible_of_fold matchRoot
  obtain ⟨F,_,colors⟩:=realize_short pw pv (ownerBit w) (ownerBit v) x y accepted
  exact ⟨representation.motion (rootMotion x y),F.groups _ _ colors⟩

theorem label_of_equivalent {w v} (pw : Packets w) (pv : Packets v)
    (cw : ConvexOwners w 0) (cv : ConvexOwners v 0)
    (sw : erasedSymmetric (V:=rowTable w) (ownerBit w)) (sv : erasedSymmetric (V:=rowTable v) (ownerBit v))
    (hw : supportedCuts (s:=0) (ok:=row_valid w) (ownerBit w))
    (hv : supportedCuts (s:=0) (ok:=row_valid v) (ownerBit v)) (eq : NativeEquivalent w v) :
    label w=label v := by
  obtain ⟨g,groups⟩:=eq
  have atoms:=((ambient_native_iff_pair pw pv cw cv g).mp groups).1
  let F:=recoverCloud g pw pv (cloud_of_bodies g atoms)
  have colors (z : OldFlag w 0) : ownerBit w z.val.1=ownerBit v (F.labels z).val.1 := by
    let n:=(registered true (rowTable w) 0 (row_valid w)).cross z 3
    have coinc:=F.common (ownerBit w) (ownerBit v) groups z n
    change commonBody _ z _ ↔ commonBody _ (F.labels z) (F.labels ((registered true (rowTable w) 0 (row_valid w)).cross z 3)) at coinc
    rw [F.crosses] at coinc
    exact Bool.eq_iff_iff.mpr ((bit_iff_common pw _ sw hw z).trans (coinc.trans (bit_iff_common pv _ sv hv (F.labels z)).symm))
  let x:OldFlag w 0:=(registered true (rowTable w) 0 (row_valid w)).rootLabel
  obtain ⟨ps,ok⟩:=F.short _ _ colors x
  exact compatible_label ok

end
end SquareHex.E01Mass.Centered.Seams.Language
#print axioms SquareHex.E01Mass.Centered.Seams.Language.compatible_label
#print axioms SquareHex.E01Mass.Centered.Seams.Language.compatible_of_fold
#print axioms SquareHex.E01Mass.Centered.Seams.Language.equivalent_of_label
#print axioms SquareHex.E01Mass.Centered.Seams.Language.label_of_equivalent
