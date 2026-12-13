import E08Row12Register
import FrontierComposedCensus
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal SquareHex.KleinNearest
noncomputable section
structure Difference (i : Fin 12) where
  key : Code
  probe : Probe
  observed : Tests.tree.eval T (mask i)=key.val
  yes : probe.run T (mask i) 0=true
  no : ∀ a,probe.run (language key).T (language key).mask a=false
  other : ∀ j : Fin 12,j≠i → ∀ a,probe.run T (mask j) a=false
theorem Difference.excludes {i : Fin 12} (z : Difference i) {Y k} (v : LegacyView Y k) :
    ¬Census.FullMaps (fam (word i)) Y := by
  rintro ⟨g,h⟩
  obtain ⟨b,ps,c⟩:=(geometry i).forces_check (MixedBatch73M0S08.packets 12) v.packet v.symmetric v.walls v.recover (h.trans v.physicalEq)
  rw [bind i,table_eq] at c
  have e:=Tests.tree.invariant c (table_eq ▸ conn) v.connected
  have last:=(eval_reader v.decoder (reader_onto v.decoder v.root (language_connected k)) Tests.tree).trans (language_key k)
  have idk : z.key=k:=Fin.ext (z.observed.symm.trans (e.trans last))
  subst k
  let l:=language z.key
  let I : Reader l.T l.T l.mask l.mask := ⟨id,fun _=>rfl,fun _ _=>rfl⟩
  obtain ⟨_,d⟩:=E01.ReaderFamilies.short_of_readers v.decoder I (s:=b) (u:=v.decoder.read b) rfl
  have q:=(z.probe.invariant c).trans (z.probe.invariant d)
  rw [z.yes,z.no] at q;contradiction
theorem Difference.apart {i j : Fin 12} (z : Difference i) (ne : j≠i) :
    ¬Census.FullMaps (fam (word i)) (fam (word j)) := by
  rintro ⟨g,h⟩;let w:=geometry j
  obtain ⟨b,ps,c⟩:=(geometry i).forces_check (MixedBatch73M0S08.packets 12) (MixedBatch73M0S08.packets 12) w.sym w.walls w.intrinsic h
  change shortChecks archived archived (literalMask (word i)) (literalMask (word j)) 0 b ps at c
  rw [bind i,bind j,table_eq] at c
  have q:=z.probe.invariant c;rw [z.yes,z.other j ne] at q;contradiction
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.Difference.excludes
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.Difference.apart
