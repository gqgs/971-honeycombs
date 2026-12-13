import FrontierAllPhysical
import FrontierCertifiedLanguages
import FrontierUsed00
import FrontierUsed01
import FrontierUsed02
import FrontierUsed03
import FrontierUsed04
import FrontierUsed05
import FrontierUsed06
import FrontierUsed07
import FrontierUsed08
import FrontierUsed09
import FrontierUsed10
import FrontierUsed11
import FrontierUsed12
import FrontierUsed13
import FrontierUsed14
import FrontierUsed15
import FrontierUsed16
import FrontierUsed17
import FrontierUsed18
import FrontierUsed19
import FrontierUsed20
import FrontierUsed21
import FrontierUsed22
import FrontierUsed23
import FrontierUsed24
import FrontierUsed25
import FrontierUsed26
import FrontierUsed27
import FrontierUsed28
import FrontierUsed29
import FrontierUsed30
import FrontierUsed31
import FrontierUsed32
import FrontierUsed33
import FrontierUsed34
import FrontierUsed35
import FrontierUsed36
import FrontierUsed37
import FrontierUsed38
import FrontierUsed39
import FrontierUsed40
import FrontierUsed41
import FrontierUsed42
import FrontierUsed43
import FrontierUsed44
import FrontierUsed45
import FrontierUsed46
import FrontierUsed47
import FrontierUsed48
import FrontierUsed49
import FrontierUsed50
import FrontierUsed51
import FrontierUsed52
import FrontierUsed53
import FrontierUsed54
import FrontierUsed55
import FrontierUsed56
import FrontierUsed57
import FrontierUsed58
import FrontierUsed59
import FrontierUsed60
import FrontierUsed61
import FrontierUsed62
import FrontierUsed63
import FrontierUsed64
import FrontierUsed65
import FrontierUsed66
import FrontierUsed67
import FrontierUsed68
import FrontierUsed69
import FrontierUsed70
import FrontierUsed71
import FrontierUsed72
import FrontierUsed73
import FrontierUsed74
import FrontierUsed75
import FrontierUsed76
import FrontierUsed77
import FrontierUsed78
import FrontierUsed79
import FrontierUsed80
import FrontierUsed81
import FrontierUsed82
import FrontierUsed83
import FrontierUsed84
import FrontierUsed85
import FrontierUsed86
import FrontierUsed87
import FrontierUsed88
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def coded : (j : RowId)→RowCoding j (row j) :=
  Fin.cases D00.coding (Fin.cases D01.coding (Fin.cases D02.coding (Fin.cases D03.coding (Fin.cases D04.coding (Fin.cases D05.coding (Fin.cases D06.coding (Fin.cases D07.coding (Fin.cases D08.coding (Fin.cases D09.coding (Fin.cases D10.coding (Fin.cases D11.coding (Fin.cases D12.coding (Fin.cases D13.coding (Fin.cases D14.coding (Fin.cases D15.coding (Fin.cases D16.coding (Fin.cases D17.coding (Fin.cases D18.coding (Fin.cases D19.coding (Fin.cases D20.coding (Fin.cases D21.coding (Fin.cases D22.coding (Fin.cases D23.coding (Fin.cases D24.coding (Fin.cases D25.coding (Fin.cases D26.coding (Fin.cases D27.coding (Fin.cases D28.coding (Fin.cases D29.coding (Fin.cases D30.coding (Fin.cases D31.coding (Fin.cases D32.coding (Fin.cases D33.coding (Fin.cases D34.coding (Fin.cases D35.coding (Fin.cases D36.coding (Fin.cases D37.coding (Fin.cases D38.coding (Fin.cases D39.coding (Fin.cases D40.coding (Fin.cases D41.coding (Fin.cases D42.coding (Fin.cases D43.coding (Fin.cases D44.coding (Fin.cases D45.coding (Fin.cases D46.coding (Fin.cases D47.coding (Fin.cases D48.coding (Fin.cases D49.coding (Fin.cases D50.coding (Fin.cases D51.coding (Fin.cases D52.coding (Fin.cases D53.coding (Fin.cases D54.coding (Fin.cases D55.coding (Fin.cases D56.coding (Fin.cases D57.coding (Fin.cases D58.coding (Fin.cases D59.coding (Fin.cases D60.coding (Fin.cases D61.coding (Fin.cases D62.coding (Fin.cases D63.coding (Fin.cases D64.coding (Fin.cases D65.coding (Fin.cases D66.coding (Fin.cases D67.coding (Fin.cases D68.coding (Fin.cases D69.coding (Fin.cases D70.coding (Fin.cases D71.coding (Fin.cases D72.coding (Fin.cases D73.coding (Fin.cases D74.coding (Fin.cases D75.coding (Fin.cases D76.coding (Fin.cases D77.coding (Fin.cases D78.coding (Fin.cases D79.coding (Fin.cases D80.coding (Fin.cases D81.coding (Fin.cases D82.coding (Fin.cases D83.coding (Fin.cases D84.coding (Fin.cases D85.coding (Fin.cases D86.coding (Fin.cases D87.coding (Fin.cases D88.coding (fun i=>Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def absKey (x : Settings) := (coded x.1).key x.2
def classKey (x : Settings) := compress (absKey x)
def physicalFamily (x : Settings) := family (address x).1 (address x).2
theorem used (x : Settings) : expand (classKey x)=absKey x := by
  obtain ⟨j,i⟩:=x;revert i;fin_cases j
  exact U00.used
  exact U01.used
  exact U02.used
  exact U03.used
  exact U04.used
  exact U05.used
  exact U06.used
  exact U07.used
  exact U08.used
  exact U09.used
  exact U10.used
  exact U11.used
  exact U12.used
  exact U13.used
  exact U14.used
  exact U15.used
  exact U16.used
  exact U17.used
  exact U18.used
  exact U19.used
  exact U20.used
  exact U21.used
  exact U22.used
  exact U23.used
  exact U24.used
  exact U25.used
  exact U26.used
  exact U27.used
  exact U28.used
  exact U29.used
  exact U30.used
  exact U31.used
  exact U32.used
  exact U33.used
  exact U34.used
  exact U35.used
  exact U36.used
  exact U37.used
  exact U38.used
  exact U39.used
  exact U40.used
  exact U41.used
  exact U42.used
  exact U43.used
  exact U44.used
  exact U45.used
  exact U46.used
  exact U47.used
  exact U48.used
  exact U49.used
  exact U50.used
  exact U51.used
  exact U52.used
  exact U53.used
  exact U54.used
  exact U55.used
  exact U56.used
  exact U57.used
  exact U58.used
  exact U59.used
  exact U60.used
  exact U61.used
  exact U62.used
  exact U63.used
  exact U64.used
  exact U65.used
  exact U66.used
  exact U67.used
  exact U68.used
  exact U69.used
  exact U70.used
  exact U71.used
  exact U72.used
  exact U73.used
  exact U74.used
  exact U75.used
  exact U76.used
  exact U77.used
  exact U78.used
  exact U79.used
  exact U80.used
  exact U81.used
  exact U82.used
  exact U83.used
  exact U84.used
  exact U85.used
  exact U86.used
  exact U87.used
  exact U88.used
def representative : OriginalKey→Settings := ![⟨0,(0 : Fin 1)⟩,⟨2,(3 : Fin 9)⟩,⟨53,(3 : Fin 9)⟩,⟨55,(3 : Fin 9)⟩,⟨3,(4 : Fin 9)⟩,⟨33,(4 : Fin 9)⟩,⟨36,(4 : Fin 9)⟩,⟨2,(5 : Fin 9)⟩,⟨33,(5 : Fin 9)⟩,⟨35,(6 : Fin 15)⟩,⟨1,(1 : Fin 9)⟩,⟨1,(2 : Fin 9)⟩,⟨1,(3 : Fin 9)⟩,⟨1,(5 : Fin 9)⟩,⟨2,(1 : Fin 9)⟩,⟨3,(1 : Fin 9)⟩,⟨4,(1 : Fin 9)⟩,⟨5,(1 : Fin 3)⟩,⟨6,(1 : Fin 3)⟩,⟨20,(1 : Fin 3)⟩,⟨21,(1 : Fin 18)⟩,⟨21,(2 : Fin 18)⟩,⟨21,(3 : Fin 18)⟩,⟨21,(4 : Fin 18)⟩,⟨21,(5 : Fin 18)⟩,⟨21,(6 : Fin 18)⟩,⟨21,(7 : Fin 18)⟩,⟨21,(8 : Fin 18)⟩,⟨21,(9 : Fin 18)⟩,⟨21,(10 : Fin 18)⟩,⟨21,(11 : Fin 18)⟩,⟨21,(12 : Fin 18)⟩,⟨21,(13 : Fin 18)⟩,⟨21,(14 : Fin 18)⟩,⟨21,(15 : Fin 18)⟩,⟨21,(16 : Fin 18)⟩,⟨21,(17 : Fin 18)⟩,⟨22,(1 : Fin 15)⟩,⟨22,(4 : Fin 15)⟩,⟨22,(5 : Fin 15)⟩,⟨22,(6 : Fin 15)⟩,⟨22,(7 : Fin 15)⟩,⟨22,(13 : Fin 15)⟩,⟨23,(1 : Fin 9)⟩,⟨23,(3 : Fin 9)⟩,⟨23,(4 : Fin 9)⟩,⟨23,(5 : Fin 9)⟩,⟨24,(1 : Fin 15)⟩,⟨24,(4 : Fin 15)⟩,⟨24,(5 : Fin 15)⟩,⟨24,(6 : Fin 15)⟩,⟨24,(7 : Fin 15)⟩,⟨24,(13 : Fin 15)⟩,⟨25,(1 : Fin 3)⟩,⟨26,(1 : Fin 3)⟩,⟨27,(1 : Fin 3)⟩,⟨28,(1 : Fin 7)⟩,⟨28,(3 : Fin 7)⟩,⟨28,(4 : Fin 7)⟩,⟨33,(1 : Fin 9)⟩,⟨34,(1 : Fin 31)⟩,⟨34,(2 : Fin 31)⟩,⟨34,(3 : Fin 31)⟩,⟨34,(4 : Fin 31)⟩,⟨34,(5 : Fin 31)⟩,⟨34,(7 : Fin 31)⟩,⟨34,(8 : Fin 31)⟩,⟨34,(9 : Fin 31)⟩,⟨34,(12 : Fin 31)⟩,⟨34,(13 : Fin 31)⟩,⟨34,(15 : Fin 31)⟩,⟨34,(19 : Fin 31)⟩,⟨34,(21 : Fin 31)⟩,⟨34,(25 : Fin 31)⟩,⟨35,(1 : Fin 15)⟩,⟨35,(7 : Fin 15)⟩,⟨36,(1 : Fin 9)⟩,⟨37,(1 : Fin 15)⟩,⟨37,(7 : Fin 15)⟩,⟨38,(1 : Fin 7)⟩,⟨38,(3 : Fin 7)⟩,⟨38,(4 : Fin 7)⟩,⟨39,(1 : Fin 3)⟩,⟨53,(1 : Fin 9)⟩,⟨54,(1 : Fin 21)⟩,⟨54,(2 : Fin 21)⟩,⟨54,(3 : Fin 21)⟩,⟨54,(4 : Fin 21)⟩,⟨54,(5 : Fin 21)⟩,⟨54,(7 : Fin 21)⟩,⟨54,(8 : Fin 21)⟩,⟨54,(9 : Fin 21)⟩,⟨54,(11 : Fin 21)⟩,⟨54,(13 : Fin 21)⟩,⟨55,(1 : Fin 9)⟩,⟨56,(1 : Fin 15)⟩,⟨56,(7 : Fin 15)⟩,⟨57,(1 : Fin 15)⟩,⟨57,(7 : Fin 15)⟩,⟨71,(1 : Fin 9)⟩,⟨72,(1 : Fin 31)⟩,⟨72,(2 : Fin 31)⟩,⟨72,(3 : Fin 31)⟩,⟨72,(4 : Fin 31)⟩,⟨72,(5 : Fin 31)⟩,⟨72,(7 : Fin 31)⟩,⟨72,(8 : Fin 31)⟩,⟨72,(9 : Fin 31)⟩,⟨72,(12 : Fin 31)⟩,⟨72,(13 : Fin 31)⟩,⟨72,(15 : Fin 31)⟩,⟨72,(19 : Fin 31)⟩,⟨72,(21 : Fin 31)⟩,⟨72,(25 : Fin 31)⟩,⟨73,(1 : Fin 15)⟩,⟨73,(7 : Fin 15)⟩,⟨74,(1 : Fin 15)⟩,⟨74,(7 : Fin 15)⟩,⟨75,(1 : Fin 9)⟩]
theorem representative_key (i : OriginalKey) : classKey (representative i)=i := by
  fin_cases i <;> rfl
theorem representative_mirror (i : OriginalKey) (Y : Set (Set Point)) (h : Census.FullMaps (physicalFamily (representative i)) Y) : ProperMaps (physicalFamily (representative i)) Y := by
  fin_cases i
  exact U00.mirror _ Y h
  exact U02.mirror _ Y h
  exact U53.mirror _ Y h
  exact U55.mirror _ Y h
  exact U03.mirror _ Y h
  exact U33.mirror _ Y h
  exact U36.mirror _ Y h
  exact U02.mirror _ Y h
  exact U33.mirror _ Y h
  exact U35.mirror _ Y h
  exact U01.mirror _ Y h
  exact U01.mirror _ Y h
  exact U01.mirror _ Y h
  exact U01.mirror _ Y h
  exact U02.mirror _ Y h
  exact U03.mirror _ Y h
  exact U04.mirror _ Y h
  exact U05.mirror _ Y h
  exact U06.mirror _ Y h
  exact U20.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U21.mirror _ Y h
  exact U22.mirror _ Y h
  exact U22.mirror _ Y h
  exact U22.mirror _ Y h
  exact U22.mirror _ Y h
  exact U22.mirror _ Y h
  exact U22.mirror _ Y h
  exact U23.mirror _ Y h
  exact U23.mirror _ Y h
  exact U23.mirror _ Y h
  exact U23.mirror _ Y h
  exact U24.mirror _ Y h
  exact U24.mirror _ Y h
  exact U24.mirror _ Y h
  exact U24.mirror _ Y h
  exact U24.mirror _ Y h
  exact U24.mirror _ Y h
  exact U25.mirror _ Y h
  exact U26.mirror _ Y h
  exact U27.mirror _ Y h
  exact U28.mirror _ Y h
  exact U28.mirror _ Y h
  exact U28.mirror _ Y h
  exact U33.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U34.mirror _ Y h
  exact U35.mirror _ Y h
  exact U35.mirror _ Y h
  exact U36.mirror _ Y h
  exact U37.mirror _ Y h
  exact U37.mirror _ Y h
  exact U38.mirror _ Y h
  exact U38.mirror _ Y h
  exact U38.mirror _ Y h
  exact U39.mirror _ Y h
  exact U53.mirror _ Y h
  exact U54.mirror _ Y h
  exact U54.mirror _ Y h
  exact U54.mirror _ Y h
  exact U54.mirror _ Y h
  exact U54.mirror _ Y h
  exact U54.mirror _ Y h
  exact U54.mirror _ Y h
  exact U54.mirror _ Y h
  exact U54.mirror _ Y h
  exact U54.mirror _ Y h
  exact U55.mirror _ Y h
  exact U56.mirror _ Y h
  exact U56.mirror _ Y h
  exact U57.mirror _ Y h
  exact U57.mirror _ Y h
  exact U71.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U72.mirror _ Y h
  exact U73.mirror _ Y h
  exact U73.mirror _ Y h
  exact U74.mirror _ Y h
  exact U74.mirror _ Y h
  exact U75.mirror _ Y h
theorem observed (x : Settings) : Tests.tree.eval (archived x.1) (literalMask x.1 (address x).2)=(absKey x).val := by
  let r := (coded x.1).decoder x.2
  exact (eval_reader r (reader_onto r 0 (language_connected _)) Tests.tree).trans (language_key _)
private theorem full_reverse {X Y} (h : Census.FullMaps X Y) : Census.FullMaps Y X := by
  obtain ⟨g,rfl⟩:=h;exact ⟨g⁻¹,by rw [←push_mul,inv_mul_cancel,push_one]⟩
private theorem full_chain {X Y Z} (a : Census.FullMaps X Y) (b : Census.FullMaps Y Z) : Census.FullMaps X Z := by
  obtain ⟨f,rfl⟩:=a;obtain ⟨g,rfl⟩:=b;exact ⟨g*f,push_mul ..⟩
private theorem full_of_proper {X Y} (h : ProperMaps X Y) : Census.FullMaps X Y := by obtain ⟨g,h,_⟩:=h;exact ⟨g,h⟩
theorem ambient_iff (x y : Settings) : Census.FullMaps (physicalFamily x) (physicalFamily y) ↔ classKey x=classKey y := by
  constructor
  · rintro ⟨g,h⟩
    let e:=all_realized x;let d:=all_realized y
    obtain ⟨a,ps,c⟩:=e.forces_check (MixedBatch73M0S07.packets x.1) (MixedBatch73M0S07.packets y.1) d.sym d.walls d.intrinsic h
    have eq:=Tests.tree.invariant c (coded x.1).connected (coded y.1).connected
    exact congrArg compress (Fin.ext ((observed x).symm.trans (eq.trans (observed y))))
  · intro eq
    have k : absKey x=absKey y := (used x).symm.trans ((congrArg expand eq).trans (used y))
    have rhs : Reader (archived y.1) (language (absKey x)).T (literalMask y.1 (address y).2) (language (absKey x)).mask := by
      rw [k];exact (coded y.1).decoder y.2
    exact readers_transport ((coded x.1).decoder x.2) rhs 0 0 (valid x.1) (valid y.1) (coded y.1).connected (reader_onto rhs 0 (language_connected _))
theorem no_split (x : Settings) (Y : Set (Set Point)) (h : Census.FullMaps (physicalFamily x) Y) : ProperMaps (physicalFamily x) Y := by
  let i:=classKey x
  have eq : Census.FullMaps (physicalFamily (representative i)) (physicalFamily x) := (ambient_iff _ _).mpr (representative_key i)
  exact (representative_mirror i _ eq).symm.trans (representative_mirror i Y (full_chain eq h))
theorem proper_iff (x y : Settings) : ProperMaps (physicalFamily x) (physicalFamily y) ↔ classKey x=classKey y :=
  ⟨fun h=>(ambient_iff x y).mp (full_of_proper h),fun h=>no_split x _ ((ambient_iff x y).mpr h)⟩
def ambient : Setoid Settings where
  r x y := Census.FullMaps (physicalFamily x) (physicalFamily y)
  iseqv := ⟨fun _=>⟨1,push_one _⟩,full_reverse,full_chain⟩
def proper : Setoid Settings where
  r x y := ProperMaps (physicalFamily x) (physicalFamily y)
  iseqv := ⟨fun _=>ProperMaps.refl _,ProperMaps.symm,ProperMaps.trans⟩
theorem census_492 : (∀ x,Small.Physical (physicalFamily x)) ∧ Nat.card Settings=492 ∧
    Nat.card (Quotient ambient)=119 ∧ Nat.card (Quotient proper)=119 := by
  have sur : Function.Surjective classKey:=fun i=>⟨_,representative_key i⟩
  have card : Nat.card (Quotient (Setoid.ker classKey))=119 := (Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ sur)).trans (by simp)
  have a : ambient=Setoid.ker classKey := Setoid.ext ambient_iff
  have p : proper=Setoid.ker classKey := Setoid.ext proper_iff
  exact ⟨all_physical,size_492,a ▸ card,p ▸ card⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.used
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.representative_key
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.representative_mirror
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.observed
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.ambient_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.proper_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.no_split
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.census_492
