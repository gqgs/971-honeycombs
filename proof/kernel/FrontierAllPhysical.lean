import FrontierRow00
import FrontierRow01
import FrontierRow02
import FrontierRow03
import FrontierRow04
import FrontierRow05
import FrontierRow06
import FrontierRow07
import FrontierRow08
import FrontierRow09
import FrontierRow10
import FrontierRow11
import FrontierRow12
import FrontierRow13
import FrontierRow14
import FrontierRow15
import FrontierRow16
import FrontierRow17
import FrontierRow18
import FrontierRow19
import FrontierRow20
import FrontierRow21
import FrontierRow22
import FrontierRow23
import FrontierRow24
import FrontierRow25
import FrontierRow26
import FrontierRow27
import FrontierRow28
import FrontierRow29
import FrontierRow30
import FrontierRow31
import FrontierRow32
import FrontierRow33
import FrontierRow34
import FrontierRow35
import FrontierRow36
import FrontierRow37
import FrontierRow38
import FrontierRow39
import FrontierRow40
import FrontierRow41
import FrontierRow42
import FrontierRow43
import FrontierRow44
import FrontierRow45
import FrontierRow46
import FrontierRow47
import FrontierRow48
import FrontierRow49
import FrontierRow50
import FrontierRow51
import FrontierRow52
import FrontierRow53
import FrontierRow54
import FrontierRow55
import FrontierRow56
import FrontierRow57
import FrontierRow58
import FrontierRow59
import FrontierRow60
import FrontierRow61
import FrontierRow62
import FrontierRow63
import FrontierRow64
import FrontierRow65
import FrontierRow66
import FrontierRow67
import FrontierRow68
import FrontierRow69
import FrontierRow70
import FrontierRow71
import FrontierRow72
import FrontierRow73
import FrontierRow74
import FrontierRow75
import FrontierRow76
import FrontierRow77
import FrontierRow78
import FrontierRow79
import FrontierRow80
import FrontierRow81
import FrontierRow82
import FrontierRow83
import FrontierRow84
import FrontierRow85
import FrontierRow86
import FrontierRow87
import FrontierRow88
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def row : (j : RowId)→RowData j :=
  Fin.cases H00.row (Fin.cases H01.row (Fin.cases H02.row (Fin.cases H03.row (Fin.cases H04.row (Fin.cases H05.row (Fin.cases H06.row (Fin.cases H07.row (Fin.cases H08.row (Fin.cases H09.row (Fin.cases H10.row (Fin.cases H11.row (Fin.cases H12.row (Fin.cases H13.row (Fin.cases H14.row (Fin.cases H15.row (Fin.cases H16.row (Fin.cases H17.row (Fin.cases H18.row (Fin.cases H19.row (Fin.cases H20.row (Fin.cases H21.row (Fin.cases H22.row (Fin.cases H23.row (Fin.cases H24.row (Fin.cases H25.row (Fin.cases H26.row (Fin.cases H27.row (Fin.cases H28.row (Fin.cases H29.row (Fin.cases H30.row (Fin.cases H31.row (Fin.cases H32.row (Fin.cases H33.row (Fin.cases H34.row (Fin.cases H35.row (Fin.cases H36.row (Fin.cases H37.row (Fin.cases H38.row (Fin.cases H39.row (Fin.cases H40.row (Fin.cases H41.row (Fin.cases H42.row (Fin.cases H43.row (Fin.cases H44.row (Fin.cases H45.row (Fin.cases H46.row (Fin.cases H47.row (Fin.cases H48.row (Fin.cases H49.row (Fin.cases H50.row (Fin.cases H51.row (Fin.cases H52.row (Fin.cases H53.row (Fin.cases H54.row (Fin.cases H55.row (Fin.cases H56.row (Fin.cases H57.row (Fin.cases H58.row (Fin.cases H59.row (Fin.cases H60.row (Fin.cases H61.row (Fin.cases H62.row (Fin.cases H63.row (Fin.cases H64.row (Fin.cases H65.row (Fin.cases H66.row (Fin.cases H67.row (Fin.cases H68.row (Fin.cases H69.row (Fin.cases H70.row (Fin.cases H71.row (Fin.cases H72.row (Fin.cases H73.row (Fin.cases H74.row (Fin.cases H75.row (Fin.cases H76.row (Fin.cases H77.row (Fin.cases H78.row (Fin.cases H79.row (Fin.cases H80.row (Fin.cases H81.row (Fin.cases H82.row (Fin.cases H83.row (Fin.cases H84.row (Fin.cases H85.row (Fin.cases H86.row (Fin.cases H87.row (Fin.cases H88.row (fun i=>Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev Settings := (j : RowId) × Fin (row j).size
def address (x : Settings) : RowId × Nat := (x.1,(row x.1).word x.2)
theorem unique_address : Function.Injective address := by
  rintro ⟨j,i⟩ ⟨k,b⟩ eq;have h : j=k:=congrArg Prod.fst eq;subst k
  have e : i=b:=(row j).distinct (congrArg Prod.snd eq);subst b;rfl
theorem all_realized (x : Settings) : Realized (address x).1 (address x).2 := (row x.1).geometry x.2
theorem all_physical (x : Settings) : Small.Physical (family (address x).1 (address x).2) := (all_realized x).physical_family
theorem size_492 : Nat.card Settings=492 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma];simp only [Fintype.card_fin];decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.unique_address
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.all_realized
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.all_physical
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.size_492
