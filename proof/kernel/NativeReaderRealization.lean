import MarkedNativeEvidence

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal
noncomputable section
variable {S U : Type*} [Fintype S] [Fintype U] {T : Table S} {V : Table U} {m : S→Bool} {n : U→Bool}

private def idReader (T : Table S) (m : S→Bool) : Reader T T m m := ⟨id,fun _=>rfl,fun _ _=>rfl⟩

/-- A full rank reader identifies the unmarked body families in exactly
the same coordinates when the target starts at the read root. -/
theorem reader_root_family (R : Reader T V m n) (s : S) (ok : Valid true T) (ov : Valid true V) :
    groupFamily T s ok m=groupFamily V (R.read s) ov n := by
  obtain ⟨ps,cm⟩:=E01.ReaderFamilies.short_of_readers R (idReader V n) (s:=s) (u:=R.read s) rfl
  exact rooted_short_same_family m n cm

theorem reader_physical (R : Reader T V m n) (s : S) (ok : Valid true T) (ov : Valid true V)
    (base : PhysicalTiling (length true) (region (s:=R.read s) (ok:=ov) n)) :
    PhysicalTiling (length true) (region (s:=s) (ok:=ok) m) := by
  have eq:=reader_root_family R s ok ov
  apply base.of_range
  ext B
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,h⟩:=(eq.symm ▸ (mem_range_self y : groupedBody n y∈groupFamily V (R.read s) ov n) :
      groupedBody n y∈groupFamily T s ok m)
    exact ⟨x,congrArg (fun K : Set Point=>flat '' K) h⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨y,h⟩:=(eq ▸ (mem_range_self x : groupedBody m x∈groupFamily T s ok m) :
      groupedBody m x∈groupFamily V (R.read s) ov n)
    exact ⟨y,congrArg (fun K : Set Point=>flat '' K) h⟩

theorem reader_align (R : Reader T V m n) (s : S) (u : U) (ok : Valid true T) (ov : Valid true V)
    (reach : ∃ w,stateWalk V u w=R.read s) :
    ∃ g : GroupOfMotions,push g (groupFamily V u ov n)=groupFamily T s ok m := by
  obtain ⟨w,hw⟩:=reach
  obtain ⟨y,hy⟩:=reached (registered true V u ov).rootLabel w
  let x:=(registered true T s ok).rootLabel
  have same : (idReader V n).read y.val.1=R.read x.val.1 := hy.trans hw
  obtain ⟨ps,h⟩:=E01.ReaderFamilies.short_of_readers (idReader V n) R same
  exact ⟨rootMotion y x,short_transports_unions n m y x h⟩

abbrev ProperMaps (X Y : Set (Set Point)) :=
  ∃ g : GroupOfMotions,push g X=Y ∧ preservesOrientation (representation.motion g)
theorem ProperMaps.refl (X : Set (Set Point)) : ProperMaps X X := ⟨1,push_one _,fun _ _ _ _=>Iff.rfl⟩
theorem ProperMaps.symm {X Y} (h : ProperMaps X Y) : ProperMaps Y X := by
  obtain ⟨g,rfl,proper⟩:=h
  refine ⟨g⁻¹,by rw [←push_mul,inv_mul_cancel,push_one],?_⟩
  intro a b c d
  have p:=proper (g.val.symm a) (g.val.symm b) (g.val.symm c) (g.val.symm d)
  change orientation _ _ _ _ ↔ orientation (g.val (g.val.symm a)) (g.val (g.val.symm b))
    (g.val (g.val.symm c)) (g.val (g.val.symm d)) at p
  simpa only [Equiv.apply_symm_apply] using p.symm

theorem ProperMaps.trans {X Y Z} (h : ProperMaps X Y) (k : ProperMaps Y Z) : ProperMaps X Z := by
  obtain ⟨g,rfl,hg⟩:=h;obtain ⟨f,rfl,hf⟩:=k
  exact ⟨f*g,push_mul ..,fun a b c d=>(hg a b c d).trans (hf _ _ _ _)⟩

theorem proper_of_fix {X Y} (fixed : push RankTwo.turn X=X) (h : ∃ g : GroupOfMotions,push g X=Y) :
    ProperMaps X Y := by
  obtain ⟨g,eq⟩:=h
  rcases RankTwo.proper_choice g with pos|pos
  · exact ⟨g,eq,pos⟩
  · exact ⟨g*RankTwo.turn,by rw [push_mul,fixed,eq],pos⟩

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.reader_physical
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.reader_align
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.proper_of_fix
