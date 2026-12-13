import E01LegacyRowData
namespace SquareHex.MixedMoves.Marked.NativeWalls
open KleinFans Template Internal
variable {S : Type*} [Fintype S] {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
def stateWalk {S : Type*} (T : Table S) (a : S) : List I4→S
  | []=>a
  | r::rs=>stateWalk T (T.next a r) rs
omit [Fintype S] in
theorem reached (x : FlagLabel T s ok) (rs : List I4) : ∃ y : FlagLabel T s ok,y.val.1=stateWalk T x.val.1 rs := by
  induction rs generalizing x with
  | nil=>exact ⟨x,rfl⟩
  | cons r rs ih=>exact ih ((registered b T s ok).cross x r)

end SquareHex.MixedMoves.Marked.NativeWalls
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace SquareHex.MixedMoves.Marked.NativeWalls.E01.Row00
open Set SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount SquareHex.E01Mass.Centered.Seams
noncomputable section
private abbrev T := DevelopedE01R00W0.T
private abbrev ok := DevelopedE01R00W0.ok
private def paths : Array (List I4) := #[[],[3],[3, 2],[3, 2, 3],[3, 2, 3, 2],[3, 2, 1],[3, 2, 1, 3],[3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 3],[3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 3]]
theorem onto (a : Fin 44) : ∃ x : FlagLabel T 0 ok,x.val.1=a := by
  obtain ⟨x,h⟩:=reached ((registered true T 0 ok).rootLabel) (paths[a.val]!)
  exact ⟨x,h.trans ((by decide +kernel : ∀ j : Fin 44,stateWalk T 0 (paths[j.val]!)=j) a)⟩

private def f0 : Folding 44 M0 := ⟨(fun i=>Fin.ofNat 22 (((0x914a9a0c53cb16adc40c8f348c6999e412396d895ea640d5a2040 : Nat) >>> (5*i.val)) % 32)),0⟩
private theorem observed0 : erased T 0=DevelopedE01R00W0.mark := funext (fun a=>(DevelopedE01R00W0.marked_word a).symm)
private theorem dataRead0 : RootRead T 0 M0 := by
  refine ⟨⟨f0.color,?_,?_⟩,f0.root,?_⟩
  · rw [observed0];decide +kernel
  · decide +kernel
  · decide +kernel
def entry0 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 0
  word := 0
  model := 0
  symmetric := observed0.symm ▸ DevelopedE01R00W0.symmetric
  supports := observed0.symm ▸ DevelopedE01R00W0.supports 0
  onto := onto
  reads := dataRead0 }
theorem unique0 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=0)
    (hm : Q.model=(entry0).model) : Q=entry0 := Q.eq_of_data _ ht hw hm
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01.Row00
namespace SquareHex.MixedMoves.Marked.NativeWalls.E01.Row01
open Set SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount SquareHex.E01Mass.Centered.Seams
noncomputable section
private abbrev T := DevelopedE01R01W0.T
private abbrev ok := DevelopedE01R01W0.ok
private def paths : Array (List I4) := #[[],[3],[3, 2],[3, 2, 3],[3, 2, 3, 2],[3, 2, 1],[3, 2, 1, 3],[3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 3],[3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1, 0, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 1, 0, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1, 0],[3, 2, 1, 3, 2, 3, 2, 1, 0, 3],[3, 2, 1, 3, 2, 3, 2, 1, 0],[3, 2, 1, 3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 0, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1, 0, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 0, 1, 2],[3, 2, 1, 3, 2, 1, 3, 2, 1, 0, 1, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1, 0, 1, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 3],[3, 2, 1, 3, 2, 3, 2, 1, 0, 1],[3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2],[3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3],[3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1, 0, 1, 2, 3, 2, 1],[3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1],[3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3],[3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3]]
theorem onto (a : Fin 44) : ∃ x : FlagLabel T 0 ok,x.val.1=a := by
  obtain ⟨x,h⟩:=reached ((registered true T 0 ok).rootLabel) (paths[a.val]!)
  exact ⟨x,h.trans ((by decide +kernel : ∀ j : Fin 44,stateWalk T 0 (paths[j.val]!)=j) a)⟩

private def f0 : Folding 44 M0 := ⟨(fun i=>Fin.ofNat 22 (((0x914a9a0c53cb16adc40c8f348c6999e412396d895ea640d5a2040 : Nat) >>> (5*i.val)) % 32)),0⟩
private theorem observed0 : erased T 0=DevelopedE01R01W0.mark := funext (fun a=>(DevelopedE01R01W0.marked_word a).symm)
private theorem dataRead0 : RootRead T 0 M0 := by
  refine ⟨⟨f0.color,?_,?_⟩,f0.root,?_⟩
  · rw [observed0];decide +kernel
  · decide +kernel
  · decide +kernel
def entry0 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 1
  word := 0
  model := 0
  symmetric := observed0.symm ▸ DevelopedE01R01W0.symmetric
  supports := observed0.symm ▸ DevelopedE01R01W0.supports 0
  onto := onto
  reads := dataRead0 }
theorem unique0 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=0)
    (hm : Q.model=(entry0).model) : Q=entry0 := Q.eq_of_data _ ht hw hm
private def f8 : Folding 44 M1 := ⟨(fun i=>Fin.ofNat 44 (((0x43e6a8b79651d29f5d57080a43a54861d3a109c326065b8cc8586a236ba51141 : Nat) >>> (6*i.val)) % 64)),43⟩
private theorem observed8 : erased T 8=DevelopedE01R01W8.mark := funext (fun a=>(DevelopedE01R01W8.marked_word a).symm)
private theorem dataRead8 : RootRead T 8 M1 := by
  refine ⟨⟨f8.color,?_,?_⟩,f8.root,?_⟩
  · rw [observed8];decide +kernel
  · decide +kernel
  · decide +kernel
def entry8 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 1
  word := 8
  model := 1
  symmetric := observed8.symm ▸ DevelopedE01R01W8.symmetric
  supports := observed8.symm ▸ DevelopedE01R01W8.supports 0
  onto := onto
  reads := dataRead8 }
theorem unique8 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=8)
    (hm : Q.model=(entry8).model) : Q=entry8 := Q.eq_of_data _ ht hw hm
private def f256 : Folding 44 M1 := ⟨(fun i=>Fin.ofNat 44 (((0x45469acd89a6213236d98090e74284c719294e90221c5577ca75459e2ea98f100 : Nat) >>> (6*i.val)) % 64)),0⟩
private theorem observed256 : erased T 256=DevelopedE01R01W256.mark := funext (fun a=>(DevelopedE01R01W256.marked_word a).symm)
private theorem dataRead256 : RootRead T 256 M1 := by
  refine ⟨⟨f256.color,?_,?_⟩,f256.root,?_⟩
  · rw [observed256];decide +kernel
  · decide +kernel
  · decide +kernel
def entry256 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 1
  word := 256
  model := 1
  symmetric := observed256.symm ▸ DevelopedE01R01W256.symmetric
  supports := observed256.symm ▸ DevelopedE01R01W256.supports 0
  onto := onto
  reads := dataRead256 }
theorem unique256 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=256)
    (hm : Q.model=(entry256).model) : Q=entry256 := Q.eq_of_data _ ht hw hm
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01.Row01
namespace SquareHex.MixedMoves.Marked.NativeWalls.E01.Row02
open Set SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount SquareHex.E01Mass.Centered.Seams
noncomputable section
private abbrev T := DevelopedE01R02W0.T
private abbrev ok := DevelopedE01R02W0.ok
private def paths : Array (List I4) := #[[],[3],[3, 2],[3, 2, 3],[3, 2, 3, 2],[3, 2, 1],[3, 2, 1, 3],[3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 3],[3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 3, 2, 1, 3, 2],[3, 2, 1, 0, 3, 2, 3, 2, 1, 3, 2],[3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 0, 3, 2, 1, 3, 2, 1],[3, 2, 1, 0, 3, 2, 3, 2, 1, 3],[3, 2, 1, 0, 3, 2, 3, 2, 1],[3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 0, 3, 2, 1, 3, 2, 3],[3, 2, 1, 0, 3, 2, 1, 3, 2],[3, 2, 1, 0, 3, 2, 1, 3],[3, 2, 1, 0, 3, 2, 1],[3, 2, 3, 2, 1, 0],[3, 2, 1, 0, 3, 2, 3, 2, 3],[3, 2, 1, 0, 3, 2, 3, 2],[3, 2, 1, 0, 3, 2, 3],[3, 2, 1, 0, 3, 2],[3, 2, 1, 0, 3],[3, 2, 1, 0],[3, 2, 1, 0, 1, 3, 2],[3, 2, 1, 0, 1, 3],[3, 2, 1, 0, 1],[3, 2, 1, 0, 1, 2],[3, 2, 1, 0, 1, 2, 3]]
theorem onto (a : Fin 44) : ∃ x : FlagLabel T 0 ok,x.val.1=a := by
  obtain ⟨x,h⟩:=reached ((registered true T 0 ok).rootLabel) (paths[a.val]!)
  exact ⟨x,h.trans ((by decide +kernel : ∀ j : Fin 44,stateWalk T 0 (paths[j.val]!)=j) a)⟩

private def f0 : Folding 44 M0 := ⟨(fun i=>Fin.ofNat 22 (((0x914a9a0c53cb16adc40c8f348c6999e412396d895ea640d5a2040 : Nat) >>> (5*i.val)) % 32)),0⟩
private theorem observed0 : erased T 0=DevelopedE01R02W0.mark := funext (fun a=>(DevelopedE01R02W0.marked_word a).symm)
private theorem dataRead0 : RootRead T 0 M0 := by
  refine ⟨⟨f0.color,?_,?_⟩,f0.root,?_⟩
  · rw [observed0];decide +kernel
  · decide +kernel
  · decide +kernel
def entry0 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 2
  word := 0
  model := 0
  symmetric := observed0.symm ▸ DevelopedE01R02W0.symmetric
  supports := observed0.symm ▸ DevelopedE01R02W0.supports 0
  onto := onto
  reads := dataRead0 }
theorem unique0 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=0)
    (hm : Q.model=(entry0).model) : Q=entry0 := Q.eq_of_data _ ht hw hm
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01.Row02
namespace SquareHex.MixedMoves.Marked.NativeWalls.E01.Row03
open Set SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount SquareHex.E01Mass.Centered.Seams
noncomputable section
private abbrev T := DevelopedE01R03W0.T
private abbrev ok := DevelopedE01R03W0.ok
private def paths : Array (List I4) := #[[],[3],[3, 2],[3, 2, 3],[3, 2, 3, 2],[3, 2, 1],[3, 2, 1, 3],[3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 3],[3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 3, 2, 1, 3, 2],[3, 2, 1, 0, 3, 2, 3, 2, 1, 3, 2],[3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 0, 3, 2, 1, 3, 2, 1],[3, 2, 1, 0, 3, 2, 3, 2, 1, 3],[3, 2, 1, 0, 3, 2, 3, 2, 1],[3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 0, 3, 2, 1, 3, 2, 3],[3, 2, 1, 0, 3, 2, 1, 3, 2],[3, 2, 1, 0, 3, 2, 1, 3],[3, 2, 1, 0, 3, 2, 1],[3, 2, 3, 2, 1, 0],[3, 2, 1, 0, 3, 2, 3, 2, 3],[3, 2, 1, 0, 3, 2, 3, 2],[3, 2, 1, 0, 3, 2, 3],[3, 2, 1, 0, 3, 2],[3, 2, 1, 0, 3],[3, 2, 1, 0],[3, 2, 1, 0, 1, 3, 2],[3, 2, 1, 0, 1, 3],[3, 2, 1, 0, 1],[3, 2, 1, 0, 1, 2],[3, 2, 1, 0, 1, 2, 3]]
theorem onto (a : Fin 44) : ∃ x : FlagLabel T 0 ok,x.val.1=a := by
  obtain ⟨x,h⟩:=reached ((registered true T 0 ok).rootLabel) (paths[a.val]!)
  exact ⟨x,h.trans ((by decide +kernel : ∀ j : Fin 44,stateWalk T 0 (paths[j.val]!)=j) a)⟩

private def f0 : Folding 44 M0 := ⟨(fun i=>Fin.ofNat 22 (((0x914a9a0c53cb16adc40c8f348c6999e412396d895ea640d5a2040 : Nat) >>> (5*i.val)) % 32)),0⟩
private theorem observed0 : erased T 0=DevelopedE01R03W0.mark := funext (fun a=>(DevelopedE01R03W0.marked_word a).symm)
private theorem dataRead0 : RootRead T 0 M0 := by
  refine ⟨⟨f0.color,?_,?_⟩,f0.root,?_⟩
  · rw [observed0];decide +kernel
  · decide +kernel
  · decide +kernel
def entry0 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 3
  word := 0
  model := 0
  symmetric := observed0.symm ▸ DevelopedE01R03W0.symmetric
  supports := observed0.symm ▸ DevelopedE01R03W0.supports 0
  onto := onto
  reads := dataRead0 }
theorem unique0 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=0)
    (hm : Q.model=(entry0).model) : Q=entry0 := Q.eq_of_data _ ht hw hm
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01.Row03
namespace SquareHex.MixedMoves.Marked.NativeWalls.E01.Row04
open Set SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount SquareHex.E01Mass.Centered.Seams
noncomputable section
private abbrev T := DevelopedE01R04W0.T
private abbrev ok := DevelopedE01R04W0.ok
private def paths : Array (List I4) := #[[],[3],[3, 2],[3, 2, 3],[3, 2, 3, 2],[3, 2, 1],[3, 2, 1, 3],[3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 3],[3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[0, 3, 2, 1, 3, 2, 1, 3, 2, 1],[0, 3, 2, 1, 3, 2, 3, 2, 1, 3],[0, 3, 2, 1, 3, 2, 3, 2, 1],[0, 3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[0, 3, 2, 1, 3, 2, 1, 3, 2, 3],[0, 3, 2, 1, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3, 2, 1, 3],[0, 3, 2, 1, 3, 2, 1],[0, 3, 2, 3, 2, 1],[0, 3, 2, 1, 3, 2, 3, 2, 3],[0, 3, 2, 1, 3, 2, 3, 2],[0, 3, 2, 1, 3, 2, 3],[0, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3],[0, 3, 2, 1],[0, 3, 2, 3, 2],[0, 3, 2, 3],[0, 3, 2],[0, 3],[0]]
theorem onto (a : Fin 44) : ∃ x : FlagLabel T 0 ok,x.val.1=a := by
  obtain ⟨x,h⟩:=reached ((registered true T 0 ok).rootLabel) (paths[a.val]!)
  exact ⟨x,h.trans ((by decide +kernel : ∀ j : Fin 44,stateWalk T 0 (paths[j.val]!)=j) a)⟩

private def f0 : Folding 44 M0 := ⟨(fun i=>Fin.ofNat 22 (((0x914a9a0c53cb16adc40c8f348c6999e412396d895ea640d5a2040 : Nat) >>> (5*i.val)) % 32)),0⟩
private theorem observed0 : erased T 0=DevelopedE01R04W0.mark := funext (fun a=>(DevelopedE01R04W0.marked_word a).symm)
private theorem dataRead0 : RootRead T 0 M0 := by
  refine ⟨⟨f0.color,?_,?_⟩,f0.root,?_⟩
  · rw [observed0];decide +kernel
  · decide +kernel
  · decide +kernel
def entry0 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 4
  word := 0
  model := 0
  symmetric := observed0.symm ▸ DevelopedE01R04W0.symmetric
  supports := observed0.symm ▸ DevelopedE01R04W0.supports 0
  onto := onto
  reads := dataRead0 }
theorem unique0 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=0)
    (hm : Q.model=(entry0).model) : Q=entry0 := Q.eq_of_data _ ht hw hm
private def f8 : Folding 44 M2 := ⟨(fun i=>Fin.ofNat 44 (((0x43e6a8b79651d29f5d57080a43a54861d3a109c326065b8cc8586a236ba51141 : Nat) >>> (6*i.val)) % 64)),43⟩
private theorem observed8 : erased T 8=DevelopedE01R04W8.mark := funext (fun a=>(DevelopedE01R04W8.marked_word a).symm)
private theorem dataRead8 : RootRead T 8 M2 := by
  refine ⟨⟨f8.color,?_,?_⟩,f8.root,?_⟩
  · rw [observed8];decide +kernel
  · decide +kernel
  · decide +kernel
def entry8 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 4
  word := 8
  model := 2
  symmetric := observed8.symm ▸ DevelopedE01R04W8.symmetric
  supports := observed8.symm ▸ DevelopedE01R04W8.supports 0
  onto := onto
  reads := dataRead8 }
theorem unique8 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=8)
    (hm : Q.model=(entry8).model) : Q=entry8 := Q.eq_of_data _ ht hw hm
private def f1024 : Folding 44 M2 := ⟨(fun i=>Fin.ofNat 44 (((0x45469acd89a6213236d98090e74284c719294e90221c5577ca75459e2ea98f100 : Nat) >>> (6*i.val)) % 64)),0⟩
private theorem observed1024 : erased T 1024=DevelopedE01R04W1024.mark := funext (fun a=>(DevelopedE01R04W1024.marked_word a).symm)
private theorem dataRead1024 : RootRead T 1024 M2 := by
  refine ⟨⟨f1024.color,?_,?_⟩,f1024.root,?_⟩
  · rw [observed1024];decide +kernel
  · decide +kernel
  · decide +kernel
def entry1024 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 4
  word := 1024
  model := 2
  symmetric := observed1024.symm ▸ DevelopedE01R04W1024.symmetric
  supports := observed1024.symm ▸ DevelopedE01R04W1024.supports 0
  onto := onto
  reads := dataRead1024 }
theorem unique1024 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=1024)
    (hm : Q.model=(entry1024).model) : Q=entry1024 := Q.eq_of_data _ ht hw hm
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01.Row04
namespace SquareHex.MixedMoves.Marked.NativeWalls.E01.Row05
open Set SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount SquareHex.E01Mass.Centered.Seams
noncomputable section
private abbrev T := DevelopedE01R05W0.T
private abbrev ok := DevelopedE01R05W0.ok
private def paths : Array (List I4) := #[[],[3],[3, 2],[3, 2, 3],[3, 2, 3, 2],[3, 2, 1],[3, 2, 1, 3],[3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 3],[3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[0, 3, 2, 1, 3, 2, 1, 3, 2, 1],[0, 3, 2, 1, 3, 2, 3, 2, 1, 3],[0, 3, 2, 1, 3, 2, 3, 2, 1],[0, 3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[0, 3, 2, 1, 3, 2, 1, 3, 2, 3],[0, 3, 2, 1, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3, 2, 1, 3],[0, 3, 2, 1, 3, 2, 1],[0, 3, 2, 3, 2, 1],[0, 3, 2, 1, 3, 2, 3, 2, 3],[0, 3, 2, 1, 3, 2, 3, 2],[0, 3, 2, 1, 3, 2, 3],[0, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3],[0, 3, 2, 1],[0, 3, 2, 3, 2],[0, 3, 2, 3],[0, 3, 2],[0, 3],[0]]
theorem onto (a : Fin 44) : ∃ x : FlagLabel T 0 ok,x.val.1=a := by
  obtain ⟨x,h⟩:=reached ((registered true T 0 ok).rootLabel) (paths[a.val]!)
  exact ⟨x,h.trans ((by decide +kernel : ∀ j : Fin 44,stateWalk T 0 (paths[j.val]!)=j) a)⟩

private def f0 : Folding 44 M0 := ⟨(fun i=>Fin.ofNat 22 (((0x914a9a0c53cb16adc40c8f348c6999e412396d895ea640d5a2040 : Nat) >>> (5*i.val)) % 32)),0⟩
private theorem observed0 : erased T 0=DevelopedE01R05W0.mark := funext (fun a=>(DevelopedE01R05W0.marked_word a).symm)
private theorem dataRead0 : RootRead T 0 M0 := by
  refine ⟨⟨f0.color,?_,?_⟩,f0.root,?_⟩
  · rw [observed0];decide +kernel
  · decide +kernel
  · decide +kernel
def entry0 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 5
  word := 0
  model := 0
  symmetric := observed0.symm ▸ DevelopedE01R05W0.symmetric
  supports := observed0.symm ▸ DevelopedE01R05W0.supports 0
  onto := onto
  reads := dataRead0 }
theorem unique0 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=0)
    (hm : Q.model=(entry0).model) : Q=entry0 := Q.eq_of_data _ ht hw hm
private def f8 : Folding 44 M3 := ⟨(fun i=>Fin.ofNat 44 (((0x43e6a8b79651d29f5d57080a43a54861d3a109c326065b8cc8586a236ba51141 : Nat) >>> (6*i.val)) % 64)),43⟩
private theorem observed8 : erased T 8=DevelopedE01R05W8.mark := funext (fun a=>(DevelopedE01R05W8.marked_word a).symm)
private theorem dataRead8 : RootRead T 8 M3 := by
  refine ⟨⟨f8.color,?_,?_⟩,f8.root,?_⟩
  · rw [observed8];decide +kernel
  · decide +kernel
  · decide +kernel
def entry8 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 5
  word := 8
  model := 3
  symmetric := observed8.symm ▸ DevelopedE01R05W8.symmetric
  supports := observed8.symm ▸ DevelopedE01R05W8.supports 0
  onto := onto
  reads := dataRead8 }
theorem unique8 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=8)
    (hm : Q.model=(entry8).model) : Q=entry8 := Q.eq_of_data _ ht hw hm
private def f256 : Folding 44 M3 := ⟨(fun i=>Fin.ofNat 44 (((0x45469acd89a6213236d98090e74284c719294e90221c5577ca75459e2ea98f100 : Nat) >>> (6*i.val)) % 64)),0⟩
private theorem observed256 : erased T 256=DevelopedE01R05W256.mark := funext (fun a=>(DevelopedE01R05W256.marked_word a).symm)
private theorem dataRead256 : RootRead T 256 M3 := by
  refine ⟨⟨f256.color,?_,?_⟩,f256.root,?_⟩
  · rw [observed256];decide +kernel
  · decide +kernel
  · decide +kernel
def entry256 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 5
  word := 256
  model := 3
  symmetric := observed256.symm ▸ DevelopedE01R05W256.symmetric
  supports := observed256.symm ▸ DevelopedE01R05W256.supports 0
  onto := onto
  reads := dataRead256 }
theorem unique256 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=256)
    (hm : Q.model=(entry256).model) : Q=entry256 := Q.eq_of_data _ ht hw hm
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01.Row05
namespace SquareHex.MixedMoves.Marked.NativeWalls.E01.Row06
open Set SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount SquareHex.E01Mass.Centered.Seams
noncomputable section
private abbrev T := DevelopedE01R06W0.T
private abbrev ok := DevelopedE01R06W0.ok
private def paths : Array (List I4) := #[[],[3],[3, 2],[3, 2, 3],[3, 2, 3, 2],[3, 2, 1],[3, 2, 1, 3],[3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 3],[3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[0, 3, 2, 1, 3, 2, 1, 3, 2, 1],[0, 3, 2, 1, 3, 2, 3, 2, 1, 3],[0, 3, 2, 1, 3, 2, 3, 2, 1],[0, 3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[0, 3, 2, 1, 3, 2, 1, 3, 2, 3],[0, 3, 2, 1, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3, 2, 1, 3],[0, 3, 2, 1, 3, 2, 1],[0, 3, 2, 3, 2, 1],[0, 3, 2, 1, 3, 2, 3, 2, 3],[0, 3, 2, 1, 3, 2, 3, 2],[0, 3, 2, 1, 3, 2, 3],[0, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3],[0, 3, 2, 1],[0, 3, 2, 3, 2],[0, 3, 2, 3],[0, 3, 2],[0, 3],[0]]
theorem onto (a : Fin 44) : ∃ x : FlagLabel T 0 ok,x.val.1=a := by
  obtain ⟨x,h⟩:=reached ((registered true T 0 ok).rootLabel) (paths[a.val]!)
  exact ⟨x,h.trans ((by decide +kernel : ∀ j : Fin 44,stateWalk T 0 (paths[j.val]!)=j) a)⟩

private def f0 : Folding 44 M0 := ⟨(fun i=>Fin.ofNat 22 (((0x914a9a0c53cb16adc40c8f348c6999e412396d895ea640d5a2040 : Nat) >>> (5*i.val)) % 32)),0⟩
private theorem observed0 : erased T 0=DevelopedE01R06W0.mark := funext (fun a=>(DevelopedE01R06W0.marked_word a).symm)
private theorem dataRead0 : RootRead T 0 M0 := by
  refine ⟨⟨f0.color,?_,?_⟩,f0.root,?_⟩
  · rw [observed0];decide +kernel
  · decide +kernel
  · decide +kernel
def entry0 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 6
  word := 0
  model := 0
  symmetric := observed0.symm ▸ DevelopedE01R06W0.symmetric
  supports := observed0.symm ▸ DevelopedE01R06W0.supports 0
  onto := onto
  reads := dataRead0 }
theorem unique0 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=0)
    (hm : Q.model=(entry0).model) : Q=entry0 := Q.eq_of_data _ ht hw hm
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01.Row06
namespace SquareHex.MixedMoves.Marked.NativeWalls.E01.Row07
open Set SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount SquareHex.E01Mass.Centered.Seams
noncomputable section
private abbrev T := DevelopedE01R07W0.T
private abbrev ok := DevelopedE01R07W0.ok
private def paths : Array (List I4) := #[[],[3],[3, 2],[3, 2, 3],[3, 2, 3, 2],[3, 2, 1],[3, 2, 1, 3],[3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 3],[3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2],[3, 2, 1, 3, 2, 1, 3, 2, 3],[3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[3, 2, 1, 3, 2, 3, 2, 1],[3, 2, 1, 3, 2, 3, 2, 1, 3],[3, 2, 1, 3, 2, 1, 3, 2, 1],[3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[3, 2, 1, 3, 2, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3],[0, 3, 2, 1, 3, 2, 1, 3, 2, 1],[0, 3, 2, 1, 3, 2, 3, 2, 1, 3],[0, 3, 2, 1, 3, 2, 3, 2, 1],[0, 3, 2, 1, 3, 2, 1, 3, 2, 3, 2],[0, 3, 2, 1, 3, 2, 1, 3, 2, 3],[0, 3, 2, 1, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3, 2, 1, 3],[0, 3, 2, 1, 3, 2, 1],[0, 3, 2, 3, 2, 1],[0, 3, 2, 1, 3, 2, 3, 2, 3],[0, 3, 2, 1, 3, 2, 3, 2],[0, 3, 2, 1, 3, 2, 3],[0, 3, 2, 1, 3, 2],[0, 3, 2, 1, 3],[0, 3, 2, 1],[0, 3, 2, 3, 2],[0, 3, 2, 3],[0, 3, 2],[0, 3],[0]]
theorem onto (a : Fin 44) : ∃ x : FlagLabel T 0 ok,x.val.1=a := by
  obtain ⟨x,h⟩:=reached ((registered true T 0 ok).rootLabel) (paths[a.val]!)
  exact ⟨x,h.trans ((by decide +kernel : ∀ j : Fin 44,stateWalk T 0 (paths[j.val]!)=j) a)⟩

private def f0 : Folding 44 M0 := ⟨(fun i=>Fin.ofNat 22 (((0x914a9a0c53cb16adc40c8f348c6999e412396d895ea640d5a2040 : Nat) >>> (5*i.val)) % 32)),0⟩
private theorem observed0 : erased T 0=DevelopedE01R07W0.mark := funext (fun a=>(DevelopedE01R07W0.marked_word a).symm)
private theorem dataRead0 : RootRead T 0 M0 := by
  refine ⟨⟨f0.color,?_,?_⟩,f0.root,?_⟩
  · rw [observed0];decide +kernel
  · decide +kernel
  · decide +kernel
def entry0 : Presentation := {
  table := T
  valid := ok
  packets := MixedBatch73M0S01.packets 7
  word := 0
  model := 0
  symmetric := observed0.symm ▸ DevelopedE01R07W0.symmetric
  supports := observed0.symm ▸ DevelopedE01R07W0.supports 0
  onto := onto
  reads := dataRead0 }
theorem unique0 (Q : Presentation) (ht : Q.table=T) (hw : Q.word=0)
    (hm : Q.model=(entry0).model) : Q=entry0 := Q.eq_of_data _ ht hw hm
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01.Row07
namespace SquareHex.MixedMoves.Marked.NativeWalls.E01
noncomputable section
def presentations : Fin 14→Presentation := ![Row00.entry0,Row01.entry0,Row01.entry8,Row01.entry256,Row02.entry0,Row03.entry0,Row04.entry0,Row04.entry8,Row04.entry1024,Row05.entry0,Row05.entry8,Row05.entry256,Row06.entry0,Row07.entry0]
def labels : Fin 14→Fin 4 := ![0,0,1,1,0,0,0,2,2,0,3,3,0,0]
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01
namespace SquareHex.MixedMoves.Canonical.Wedges.Spokes
end SquareHex.MixedMoves.Canonical.Wedges.Spokes
