import E01WallDictionaryL000
import E01WallDictionaryL008
import E01WallDictionaryL016
import E01WallDictionaryL024
import E01WallDictionaryL032
import E01WallDictionaryL040
import E01WallDictionaryL048
import E01WallDictionaryL056
import E01WallDictionaryL064
import E01WallDictionaryL072
import E01WallDictionaryL080
import E01WallDictionaryL088
import E01WallDictionaryL096
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
private theorem all_rows : ∀ i : Fin K,(∀ t,D.signs i t=true → Side true t (D.vec i)) ∧
    (∀ e,(h : D.move i e<K) → Pull true e (D.vec i) (D.vec ⟨_,h⟩)) := by
  intro i;fin_cases i
  · exact at_0
  · exact at_1
  · exact at_2
  · exact at_3
  · exact at_4
  · exact at_5
  · exact at_6
  · exact at_7
  · exact at_8
  · exact at_9
  · exact at_10
  · exact at_11
  · exact at_12
  · exact at_13
  · exact at_14
  · exact at_15
  · exact at_16
  · exact at_17
  · exact at_18
  · exact at_19
  · exact at_20
  · exact at_21
  · exact at_22
  · exact at_23
  · exact at_24
  · exact at_25
  · exact at_26
  · exact at_27
  · exact at_28
  · exact at_29
  · exact at_30
  · exact at_31
  · exact at_32
  · exact at_33
  · exact at_34
  · exact at_35
  · exact at_36
  · exact at_37
  · exact at_38
  · exact at_39
  · exact at_40
  · exact at_41
  · exact at_42
  · exact at_43
  · exact at_44
  · exact at_45
  · exact at_46
  · exact at_47
  · exact at_48
  · exact at_49
  · exact at_50
  · exact at_51
  · exact at_52
  · exact at_53
  · exact at_54
  · exact at_55
  · exact at_56
  · exact at_57
  · exact at_58
  · exact at_59
  · exact at_60
  · exact at_61
  · exact at_62
  · exact at_63
  · exact at_64
  · exact at_65
  · exact at_66
  · exact at_67
  · exact at_68
  · exact at_69
  · exact at_70
  · exact at_71
  · exact at_72
  · exact at_73
  · exact at_74
  · exact at_75
  · exact at_76
  · exact at_77
  · exact at_78
  · exact at_79
  · exact at_80
  · exact at_81
  · exact at_82
  · exact at_83
  · exact at_84
  · exact at_85
  · exact at_86
  · exact at_87
  · exact at_88
  · exact at_89
  · exact at_90
  · exact at_91
  · exact at_92
  · exact at_93
  · exact at_94
  · exact at_95
  · exact at_96
  · exact at_97
  · exact at_98
theorem correct : D.Correct true := ⟨fun i=>(all_rows i).1,fun i=>(all_rows i).2⟩
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.correct
