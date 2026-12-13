import NativeFlagLanguageComparison
import NativeRowMirror
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set _root_.Census _root_.Census.Geometry _root_.Census.Geometry.Orientation _root_.Census.Projective
open Canonical PairSearch Internal KleinFans Template FreeInventory.Variable.Polygon
open private sense senseHom scale sense_sq proper_of_sense frame_ne from SmallEvenPlacement
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
private def Z : Matrix I4 I4 ℝ := !![0,1,0,0;1,0,0,0;-1,1,1,0;-1,1,0,1]
private theorem detZ : Z.det = -1 := by
  have minor : Z.submatrix Fin.succ (Fin.succAbove (1:I4))=(!![1,0,0;-1,1,0;-1,0,1] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j;fin_cases i <;> fin_cases j <;> rfl
  have detMinor : (!![1,0,0;-1,1,0;-1,0,1] : Matrix (Fin 3) (Fin 3) ℝ).det=1 := by
    rw [Matrix.det_fin_three]
    change (1:ℝ)*1*1-1*0*0-0*(-1)*1+0*0*(-1)+0*(-1)*0-0*1*(-1)=1
    norm_num
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  rw [show Z 0 0=0 from rfl,show Z 0 1=1 from rfl,show Z 0 2=0 from rfl,show Z 0 3=0 from rfl,minor,detMinor]
  norm_num

private theorem lifted_row (p : Quad) (i : I4) : (Orientation.lifted p).row i=unitLift (p i) := by
  funext j;fin_cases j <;> simp [Orientation.lifted,Orientation.coord,unitLift,hom,four,div_eq_mul_inv,mul_comm]

theorem zero_reverses_frame : normVolume ((element true 0).val ∘ RankTwo.sites) = -normVolume RankTwo.sites := by
  have c (i k : I4) : coeff true 0 k i=Z i k := by
    fin_cases i <;> fin_cases k <;> norm_num [coeff,reads,longMove,zval,Z]
  have matrix : Orientation.lifted ((element true 0).val ∘ RankTwo.sites)=Z*Orientation.lifted RankTwo.sites := by
    ext i j
    have h:=motion_columns true 0 i
    change unitLift ((element true 0).val (RankTwo.sites i))=combine (fun k=>coeff true 0 k i) (frame true 0) at h
    change (Orientation.lifted ((element true 0).val ∘ RankTwo.sites)).row i j=_
    rw [lifted_row];change unitLift ((element true 0).val (RankTwo.sites i)) j=_;rw [h]
    simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mul_apply,c]
    apply Finset.sum_congr rfl
    intro k _;change Z i k*(unitLift (RankTwo.sites k)) j=Z i k*(Orientation.lifted RankTwo.sites).row k j
    rw [lifted_row]
  change (Orientation.lifted _).det= -(Orientation.lifted _).det
  rw [matrix,Matrix.det_mul,detZ,neg_one_mul]

private theorem sense_zero : senseHom (element true 0) = -1 := by
  change normVolume ((element true 0).val ∘ RankTwo.sites)/normVolume RankTwo.sites= -1
  rw [zero_reverses_frame,neg_div,div_self frame_ne]

theorem no_split_at_fixed_edge {S : Type} [Fintype S] {T : Table S} (s : S) (v : Valid true T)
    (m : S→Bool) (a : S) (reach : ∃ w,stateWalk T s w=a)
    (fixed : T.next a 0=a) (edge : code true T a 0=0) (Y : Set (Set Point))
    (h : Census.FullMaps (groupFamily T s v m) Y) : ProperMaps (groupFamily T s v m) Y := by
  obtain ⟨w,hw⟩:=reach
  let A:=registered true T s v
  obtain ⟨x,hx⟩:=reached A.rootLabel w
  have same : x.val.1=a:=hx.trans hw
  let y:=A.cross x 0
  let I : Reader T T m m := ⟨id,fun _=>rfl,fun _ _=>rfl⟩
  have state : I.read x.val.1=I.read y.val.1 := by change x.val.1=T.next x.val.1 0;rw [same,fixed]
  obtain ⟨ps,hc⟩:=E01.ReaderFamilies.short_of_readers I I state
  have symmetry : push (rootMotion x y) (groupFamily T s v m)=groupFamily T s v m := short_transports_unions m m x y hc
  have form : rootMotion x y=x.val.2*element true 0*x.val.2⁻¹ := by
    change x.val.2*element true (code true T x.val.1 0)*x.val.2⁻¹=_
    rw [same,edge]
  have neg : senseHom (rootMotion x y) = -1 := by
    rw [form,map_mul,map_mul,sense_zero]
    have unit := sense_sq x.val.2
    change (senseHom x.val.2)^2=1 at unit
    have ne : senseHom x.val.2≠0 := by intro hz;rw [hz] at unit;norm_num at unit
    have mul := senseHom.map_mul x.val.2 x.val.2⁻¹
    rw [mul_inv_cancel,map_one] at mul
    linarith
  obtain ⟨g,hg⟩:=h
  have u:=sense_sq g
  change (senseHom g)^2=1 at u
  rcases sq_eq_one_iff.mp u with plus|minus
  · exact ⟨g,hg,proper_of_sense _ plus⟩
  · refine ⟨g*rootMotion x y,by rw [push_mul,symmetry,hg],proper_of_sense _ ?_⟩
    rw [map_mul,minus,neg];norm_num
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.zero_reverses_frame
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.no_split_at_fixed_edge
