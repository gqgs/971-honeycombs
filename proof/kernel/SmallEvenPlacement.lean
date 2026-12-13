import NativeReaderRealization
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set _root_.Census _root_.Census.Geometry _root_.Census.Geometry.Orientation
open Canonical PairSearch Internal KleinFans Template _root_.Census.Projective FreeInventory.Variable.Polygon
noncomputable section

private theorem frame_ne : normVolume RankTwo.sites≠0 := by
  have rows : (Orientation.lifted RankTwo.sites).row=frame true 0 := by
    funext i j
    fin_cases j <;> simp [Orientation.lifted,Orientation.coord,frame,RankTwo.sites,unitLift,hom,four,div_eq_mul_inv,mul_comm]
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det (Orientation.lifted RankTwo.sites)).mp
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  rw [rows]
  exact linearIndependent_of_top_le_span_of_card_eq_finrank (frame_spans true 0).ge (Module.finrank_pi ℝ).symm

private def sense (g : GroupOfMotions) := normVolume (g.val ∘ RankTwo.sites)/normVolume RankTwo.sites
private theorem scale (g : GroupOfMotions) (p : Quad) : normVolume (g.val ∘ p)=sense g*normVolume p := by
  have h1:=product_motion (representation.motion g) RankTwo.sites p
  have h2:=product_motion (representation.motion g) RankTwo.sites RankTwo.sites
  change normVolume (g.val ∘ RankTwo.sites)*normVolume (g.val ∘ p)=_ at h1
  change normVolume (g.val ∘ RankTwo.sites)*normVolume (g.val ∘ RankTwo.sites)=_ at h2
  rcases mul_self_eq_mul_self_iff.mp h2 with hp|hn
  · rw [sense,hp,div_self frame_ne,one_mul]
    rw [hp] at h1
    exact mul_left_cancel₀ frame_ne h1
  · rw [sense,hn,neg_div,div_self frame_ne,neg_one_mul]
    apply mul_left_cancel₀ frame_ne
    rw [hn,neg_mul] at h1
    linarith
private theorem sense_sq (g : GroupOfMotions) : sense g^2=1 := by
  have h:=product_motion (representation.motion g) RankTwo.sites RankTwo.sites
  change normVolume (g.val ∘ RankTwo.sites)*normVolume (g.val ∘ RankTwo.sites)=_ at h
  rw [sense,div_pow, sq, sq,h,div_self (mul_ne_zero frame_ne frame_ne)]
private def senseHom : GroupOfMotions→*ℝ where
  toFun := sense
  map_one' := div_self frame_ne
  map_mul' g h := by
    change normVolume (g.val ∘ (h.val ∘ RankTwo.sites))/_=sense g*sense h
    rw [scale];exact mul_div_assoc .. 
private theorem proper_of_sense (g : GroupOfMotions) (h : senseHom g=1) :
    preservesOrientation (representation.motion g) := by
  apply (RankTwo.proper_iff _).mpr
  intro p
  apply (normVolume_pos _).symm.trans
  change (0<normVolume (g.val ∘ p)) ↔ _
  rw [scale,show sense g=1 from h,one_mul]
  exact normVolume_pos p

def letters {S} (T : Table S) (a : S) : List I4→List (Fin 22)
  | []=>[]
  | r::rs=>code true T a r :: letters T (T.next a r) rs

theorem even_proper (w : List (Fin 22)) (even : ∀ e : Fin 22,w.count e%2=0) :
    preservesOrientation (representation.motion ((w.map (element true)).prod)) := by
  apply proper_of_sense
  rw [map_list_prod,List.map_map,Finset.prod_list_map_count]
  apply Finset.prod_eq_one
  intro i _
  have exp : w.count i=2*(w.count i/2) := by have h:=even i;omega
  rw [exp,pow_mul]
  change (sense (element true i)^2)^_=1
  rw [sense_sq,one_pow]

private theorem placed_path {S} {T : Table S} {s} {v : Valid true T}
    (x : FlagLabel T s v) (w : List I4) : ∃ y : FlagLabel T s v,
      y.val.1=stateWalk T x.val.1 w ∧ y.val.2=x.val.2*((letters T x.val.1 w).map (element true)).prod := by
  induction w generalizing x with
  | nil=>exact ⟨x,rfl,by simp [letters]⟩
  | cons r rs ih=>
    obtain ⟨y,state,pose⟩:=ih ((registered true T s v).cross x r)
    exact ⟨y,state,by rw [pose];change (x.val.2*element true (code true T x.val.1 r))*_=_;
                      simp [letters,mul_assoc];rfl⟩

theorem aligned_even {S U} [Fintype S] [Fintype U] {T : Table S} {V : Table U} {m : S→Bool} {n : U→Bool}
    (R : Reader T V m n) (s : S) (u : U) (v : Valid true T) (z : Valid true V) (w : List I4)
    (reach : stateWalk V u w=R.read s) (par : ∀ e,(letters V u w).count e%2=0) :
    ProperMaps (groupFamily T s v m) (groupFamily V u z n) := by
  let x:=(registered true T s v).rootLabel
  let I : Reader V V n n := ⟨id,fun _=>rfl,fun _ _=>rfl⟩
  obtain ⟨y,sy,pose⟩:=placed_path (registered true V u z).rootLabel w
  have read : R.read x.val.1=I.read y.val.1 := (sy.trans reach).symm
  obtain ⟨ps,h⟩:=E01.ReaderFamilies.short_of_readers R I read
  change y.val.2=1*((letters V u w).map (element true)).prod at pose
  have a : rootMotion x y=((letters V u w).map (element true)).prod := by
    change y.val.2*(1:GroupOfMotions)⁻¹=_
    simp [pose]
  exact ⟨rootMotion x y,short_transports_unions m n x y h,a.symm ▸ even_proper _ par⟩

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.even_proper
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.aligned_even
