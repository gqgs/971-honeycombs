import E04ErasedFacetWitnesses

namespace SquareHex.MixedMoves.Marked.NativeWalls.SampleRankTwo
open Set Census Census.Geometry Canonical KleinFans Template Internal
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 400000

theorem e01_loop (i : Fin 14) : (rowTable i).next 0 2=0 ∧ (rowTable i).tag 0=0 := by
  exact (by decide +kernel : ∀ i : Fin 14,(rowTable i).next 0 2=0 ∧ (rowTable i).tag 0=0) i
theorem e04_loop : E04.T.next 0 2=0 ∧ E04.T.tag 0=0 := by rw [E04.table_eq];decide +kernel

theorem single_return {S : Type*} (T : Table S) (s : S) (ok : Valid true T)
    (loop : T.next s 2=s) (cube : T.tag s=0) : element true 2∈(registered true T s ok).returns := by
  let A:=registered true T s ok
  let y:=A.cross A.rootLabel 2
  have two : code true T s 2=2 := by rw [code,loop,cube];decide +kernel
  have eq : y.val=(s,element true 2) := by
    apply Prod.ext
    · exact loop
    · change (1 : GroupOfMotions)*element true (code true T s 2)=_
      rw [one_mul,two]
  change A.system.Walk (s,1) (s,element true 2)
  rw [←eq];exact y.property

theorem return_preserves_marks {S : Type*} [Fintype S] (T : Table S) (s : S) (ok : Valid true T)
    (m : S→Bool) (g : GroupOfMotions) (ret : g∈(registered true T s ok).returns) :
    push g (groupFamily T s ok m)=groupFamily T s ok m := by
  classical
  let A:=registered true T s ok
  let y : A.Label:=⟨(s,g),ret⟩
  have pose : rootMotion A.rootLabel y=g := by change g*(1:GroupOfMotions)⁻¹=g;simp
  let ps:=Finset.univ.filter (fun p : S × S=>p.1=p.2)
  have diag : shortChecks T T m m s s ps := by
    refine ⟨by simp [ps],?_⟩
    rintro ⟨i,j⟩ h
    have eq : i=j := by simpa [ps] using h
    subst j;exact ⟨rfl,fun _=>by simp [ps]⟩
  have tr:=short_transports_unions m m A.rootLabel y diag
  rw [pose] at tr;exact tr

theorem fixes_family (k : E04.FourWords.Settings) :
    push (element true 2) (E04.FourWords.settingFamily k)=E04.FourWords.settingFamily k := by
  cases k with
  | inl j =>
    change push _ (E01.sampleFamily j)=E01.sampleFamily j
    rw [E01.sample_equal]
    let i:=E01.referenceRow j
    have lit : bodyFamily (E01.bodiesAt i)=nativeFamily i 0 := (E01.literal_family_eq i).trans (manuscript_family i)
    change push _ (bodyFamily (E01.bodiesAt i))=bodyFamily (E01.bodiesAt i)
    rw [lit]
    exact return_preserves_marks (rowTable i) 0 (row_valid i) (ownerBit i) _
      (single_return _ _ _ (e01_loop i).1 (e01_loop i).2)
  | inr i =>
    exact (E04.FourWords.ambient_iff i i _).mpr ⟨single_return _ _ _ e04_loop.1 e04_loop.2,rfl⟩

end
end SquareHex.MixedMoves.Marked.NativeWalls.SampleRankTwo
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.SampleRankTwo.e01_loop
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.SampleRankTwo.e04_loop
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.SampleRankTwo.single_return
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.SampleRankTwo.return_preserves_marks
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.SampleRankTwo.fixes_family
