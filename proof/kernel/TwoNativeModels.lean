import NativeRowHighRealized
import NativeRowFourRealized

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
open Set Census Census.Geometry SquareHex.KleinNearest Canonical KleinFans Template Internal
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def table : Fin 2→Table (Fin 66) := ![High.T,Four.T]
def mark : Fin 2→Fin 66→Bool := ![High.marks,Four.marks]
def query : Fin 2→Probe := ![High.probe,Four.probe]

theorem valid (i : Fin 2) : Valid true (table i) := by fin_cases i;exact High.valid;exact Four.valid
theorem packets (i : Fin 2) : ∀ a r,Nonempty (Packet true (table i) a r) := by
  fin_cases i;exact High.pk;exact Four.pk
theorem realized (i : Fin 2) (s : Fin 66) : Evidence (table i) s (valid i) (mark i) := by
  fin_cases i;exact High.realized s;exact Four.realized s
theorem route_ok (i : Fin 2) : ∀ a,stateWalk (table i) 0 (E04.route a)=a := by
  fin_cases i;exact High.from_zero;exact Four.from_zero

abbrev familyAt (i : Fin 2) (s : Fin 66) := groupFamily (table i) s (valid i) (mark i)
theorem accepts (i : Fin 2) : (query i).run (table i) (mark i) 0=true := by
  fin_cases i
  · change High.probe.run High.T High.marks 0=true;rw [High.bind];exact High.accepts
  · change Four.probe.run Four.T Four.marks 0=true;rw [Four.bind];exact Four.accepts

private theorem e01_no (i : Fin 2) (j : Fin 14) : ∀ a,(query i).run (rowTable j) (ownerBit j) a=false := by
  fin_cases i <;> fin_cases j <;> decide +kernel
private theorem e04_no (i : Fin 2) (j : Fin 4) : ∀ a,(query i).run E04.T (E04.FourWords.literal j) a=false := by
  rw [E04.FourWords.binding,E04.table_eq];fin_cases i <;> fin_cases j <;> decide +kernel
private theorem different (i j : Fin 2) (ne : i≠j) : ∀ a,(query i).run (table j) (mark j) a=false := by
  fin_cases i <;> fin_cases j
  · contradiction
  · change ∀ a,High.probe.run Four.T Four.marks a=false;rw [Four.bind,Four.table_eq];decide +kernel
  · change ∀ a,Four.probe.run High.T High.marks a=false;rw [High.bind,High.table_eq];decide +kernel
  · contradiction

private theorem impossible {U : Type*} {V : Table U} {n : U→Bool} {i : Fin 2}
    (no : ∀ a,(query i).run V n a=false) (h : ∃ a ps,shortChecks (table i) V (mark i) n 0 a ps) : False := by
  obtain ⟨a,ps,c⟩:=h
  have eq:=(query i).invariant c
  rw [accepts,no] at eq
  contradiction

theorem disjoint_old (i : Fin 2) (j : E04.FourWords.Settings) (g : GroupOfMotions) :
    push g (familyAt i 0)≠E04.FourWords.settingFamily j := by
  intro eq
  cases j with
  | inl k =>
    let a:=E01.referenceRow k
    have old : E01.sampleFamily k=nativeFamily a 0 :=
      (E01.sample_equal k).trans ((E01.literal_family_eq a).trans (manuscript_family a))
    exact impossible (e01_no i a) ((realized i 0).forces_check (packets i)
      (row_packets a) (row_symmetric a) (row_supports a 0) (family_recovered (row_packets a) (all_convex_owners a 0))
      (eq.trans old))
  | inr k =>
    let Z:=E04.FourWords.realized k
    exact impossible (e04_no i k) ((realized i 0).forces_check (packets i)
      E04.WordFour.packets Z.sym Z.support Z.intrinsic eq)

theorem two_iff (i j : Fin 2) : (∃ g : GroupOfMotions,push g (familyAt i 0)=familyAt j 0) ↔ i=j := by
  constructor
  · rintro ⟨g,eq⟩;by_contra ne
    exact impossible (different i j ne) ((realized i 0).forces_check (packets i) (packets j)
      (realized j 0).sym (realized j 0).walls (realized j 0).intrinsic eq)
  · rintro rfl;exact ⟨1,push_one _⟩

theorem turn_fixes (i : Fin 2) : push RankTwo.turn (familyAt i 0)=familyAt i 0 := by
  apply SampleRankTwo.return_preserves_marks
  apply SampleRankTwo.single_return
  · fin_cases i
    · change High.T.next 0 2=0;rw [High.table_eq];decide +kernel
    · change Four.T.next 0 2=0;rw [Four.table_eq];decide +kernel
  · fin_cases i
    · change High.T.tag 0=0;rw [High.table_eq];decide +kernel
    · change Four.T.tag 0=0;rw [Four.table_eq];decide +kernel

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.realized
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.disjoint_old
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.two_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.turn_fixes
