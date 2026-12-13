import NativeE15Classify
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal KleinFans Template
open Canonical.ConvexRegions.EndpointMarks SquareHex.EndpointOrbits SquareHex.KleinNearest
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

theorem word_bound (j u k) : wordAt j u k<2^(leaders (facetEdges (T (z j)))).length := by
  simpa only [wordAt,pulledWord,word,List.length_map] using
    pack_small ((leaders (facetEdges (T (z j)))).map (fun a=>erased (table k) (targetWord k) (rd u a)))

def reading (j u k) (h : yes j u k=true) :
    Reader (T (z j)) (table k) (erased (T (z j)) (wordAt j u k)) (mark k) := by
  let ok := (hd u).map_of_compatible (shared _) ((compatible ..).mpr h)
  let raw := pullReader ok (targetWord k)
  exact ⟨rd u,fun a=>Prod.ext (ok.1 a) ((congrArg Prod.snd (raw.obs a)).trans (congrFun (target_bits k) (rd u a)).symm),ok.2⟩

theorem normalized_words (j k w) :
    w∈allowedWords (T (z j)) (table k) (mark k) ↔ ∃ u,yes j u k=true ∧ w=wordAt j u k := by
  rw [mem_allowed]
  constructor
  · rintro ⟨small,⟨R⟩⟩
    have rel : Retains (T id) (fastRef k) R.read := by
      rw [←fastRef_eq];refine ⟨fun a=>congrArg Prod.fst (R.obs a),fun a r=>?_⟩
      fin_cases r
      · exact R.step a 1
      · exact R.step a 2
      · exact R.step a 3
    obtain ⟨u,hs⟩:=retained_maps rel
    have comp : (hd u).Compatible (z j) k := by
      intro a
      have v : R.read (z j a)=(fastRef k).next (R.read a) 0 :=
        (R.step a 0).trans (congrArg (fun B : Table (Fin 66)=>B.next (R.read a) 0) (fastRef_eq k))
      simpa only [hs] using v
    have pos:=(compatible j u k).mp comp
    refine ⟨u,pos,bounded_ext (T (z j)) (u:=w) (v:=wordAt j u k) small (word_bound j u k) fun a=>?_⟩
    exact (congrArg Prod.snd (R.obs a)).trans ((congrArg (mark k) (congrFun hs a)).trans
      (congrArg Prod.snd ((reading j u k pos).obs a)).symm)
  · rintro ⟨u,h,hw⟩
    exact hw.symm ▸ And.intro (word_bound j u k) (Nonempty.intro (reading j u k h))

theorem decoder_transport {X Y L : Type*} {A : Table X} {B : Table Y} {m v}
    (D : Decoder L) (R : Reader A B m v) (a : X) : D.run A m a=D.run B v (R.read a) := by
  have walkEq (w : List I4) (x : X) : R.read (stateWalk A x w)=stateWalk B (R.read x) w := by
    induction w generalizing x with
    | nil=>rfl
    | cons r w ih=>exact (ih (A.next x r)).trans (congrArg (fun y=>stateWalk B y w) (R.step x r))
  induction D with
  | leaf=>rfl
  | ask p t b y n hy hn=>
    have obs:=R.obs (stateWalk A a p)
    rw [walkEq] at obs
    simp only [Decoder.run,obs,hy,hn]

theorem roots_distinct {j k u v} (hu : yes j u k=true) (hv : yes j v k=true)
    (eq : wordAt j u k=wordAt j v k) : u=v := by
  apply roots_injective
  have determine (r : U) (h : yes j r k=true) :
      (decoder k).run (T (z j)) (erased (T (z j)) (wordAt j r k)) 0=rd r 0 :=
    (decoder_transport (decoder k) (reading j r k h) 0).trans (separates k _)
  exact (determine u hu).symm.trans ((congrArg (fun w=>(decoder k).run (T (z j)) (erased (T (z j)) w) 0) eq).trans (determine v hv))

theorem ambient_word_iff (j k w) {v : Valid true (T (z j))}
    (E : Evidence (T (z j)) 0 v (erased (T (z j)) w))
    (pk : ∀ a r,Nonempty (Packet true (T (z j)) a r))
    (bound : w<2^(leaders (facetEdges (T (z j)))).length) :
    (∃ g : GroupOfMotions,push g (groupFamily (T (z j)) 0 v (erased (T (z j)) w))=familyAt k 0) ↔
      ∃ u,yes j u k=true ∧ w=wordAt j u k := by
  rw [ambient_iff_reader E pk (reachable _) k (decoder k) (separates k),←normalized_words,mem_allowed]
  simp only [bound,true_and]
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.normalized_words
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.roots_distinct
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.ambient_word_iff
