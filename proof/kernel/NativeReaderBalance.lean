import NativeLiftH08B00
import NativeLiftH08B06
import NativeLiftH08B12
import NativeLiftH08B18
import NativeLiftH08B24
import NativeLiftH08B30
import NativeLiftH08B36
import NativeLiftH08B42
import NativeLiftH08B48
import NativeLiftH08B54
import NativeLiftH09B00
import NativeLiftH09B06
import NativeLiftH09B12
import NativeLiftH09B18
import NativeLiftH09B24
import NativeLiftH09B30
import NativeLiftH09B36
import NativeLiftH09B42
import NativeLiftH09B48
import NativeLiftH09B54
import NativeLiftH10B00
import NativeLiftH10B06
import NativeLiftH10B12
import NativeLiftH10B18
import NativeLiftH10B24
import NativeLiftH10B30
import NativeLiftH10B36
import NativeLiftH10B42
import NativeLiftH10B48
import NativeLiftH10B54
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def extra : Fin 180 → Entry := ![H08.r14w1048580_entry,H08.r18w2097156_entry,H08.r19w65540_entry,H08.r20w131076_entry,H08.r21w1048580_entry,H08.r25w2097156_entry,H08.r26w65540_entry,H08.r27w131076_entry,H08.r44w8192_entry,H08.r45w8192_entry,H08.r46w16384_entry,H08.r47w16384_entry,H08.r64w4_entry,H08.r67w4_entry,H08.r68w4_entry,H08.r69w4_entry,H08.r78w8192_entry,H08.r79w8192_entry,H08.r80w8192_entry,H08.r81w8192_entry,H08.r82w4_entry,H08.r85w4_entry,H08.r86w4_entry,H08.r87w4_entry,H08.r98w8192_entry,H08.r99w8192_entry,H08.r100w8192_entry,H08.r101w8192_entry,H08.r112w8192_entry,H08.r113w8192_entry,H08.r114w16384_entry,H08.r115w16384_entry,H08.r116w4_entry,H08.r117w4_entry,H08.r118w4_entry,H08.r121w4_entry,H08.r122w4_entry,H08.r123w4_entry,H08.r124w4_entry,H08.r127w4_entry,H08.r136w8192_entry,H08.r137w8192_entry,H08.r138w16384_entry,H08.r139w16384_entry,H08.r148w4_entry,H08.r149w4_entry,H08.r150w4_entry,H08.r153w4_entry,H08.r162w8192_entry,H08.r163w8192_entry,H08.r164w8192_entry,H08.r165w8192_entry,H08.r166w4_entry,H08.r167w4_entry,H08.r168w4_entry,H08.r171w4_entry,H08.r184w8192_entry,H08.r185w8192_entry,H08.r186w8192_entry,H08.r187w8192_entry,H09.r14w2097184_entry,H09.r18w4194368_entry,H09.r19w131104_entry,H09.r20w262208_entry,H09.r22w2097216_entry,H09.r23w1048608_entry,H09.r26w65568_entry,H09.r27w131136_entry,H09.r40w32768_entry,H09.r41w131072_entry,H09.r46w32768_entry,H09.r47w131072_entry,H09.r65w64_entry,H09.r66w32_entry,H09.r68w32_entry,H09.r69w64_entry,H09.r74w32768_entry,H09.r75w32768_entry,H09.r80w32768_entry,H09.r81w32768_entry,H09.r82w32_entry,H09.r85w64_entry,H09.r86w32_entry,H09.r87w64_entry,H09.r94w32768_entry,H09.r95w32768_entry,H09.r100w32768_entry,H09.r101w32768_entry,H09.r108w32768_entry,H09.r109w131072_entry,H09.r114w32768_entry,H09.r115w131072_entry,H09.r128w32768_entry,H09.r129w131072_entry,H09.r134w32768_entry,H09.r135w131072_entry,H09.r136w32_entry,H09.r137w32_entry,H09.r138w32_entry,H09.r141w32_entry,H09.r142w32_entry,H09.r143w32_entry,H09.r145w32_entry,H09.r146w32_entry,H09.r156w32768_entry,H09.r157w32768_entry,H09.r162w32768_entry,H09.r163w32768_entry,H09.r166w32_entry,H09.r167w32_entry,H09.r169w32_entry,H09.r170w32_entry,H09.r176w32768_entry,H09.r177w32768_entry,H09.r182w32768_entry,H09.r183w32768_entry,H09.r184w32_entry,H09.r185w32_entry,H09.r186w32_entry,H09.r189w32_entry,H10.r10w131072_entry,H10.r11w131072_entry,H10.r19w131104_entry,H10.r20w262208_entry,H10.r21w1048608_entry,H10.r25w2097216_entry,H10.r26w65568_entry,H10.r27w131136_entry,H10.r44w32768_entry,H10.r45w32768_entry,H10.r46w131072_entry,H10.r47w131072_entry,H10.r64w32_entry,H10.r67w64_entry,H10.r68w32_entry,H10.r69w64_entry,H10.r78w32768_entry,H10.r79w32768_entry,H10.r80w32768_entry,H10.r81w32768_entry,H10.r82w32_entry,H10.r85w64_entry,H10.r86w32_entry,H10.r87w64_entry,H10.r98w32768_entry,H10.r99w32768_entry,H10.r100w32768_entry,H10.r101w32768_entry,H10.r112w32768_entry,H10.r113w32768_entry,H10.r114w131072_entry,H10.r115w131072_entry,H10.r132w32768_entry,H10.r133w32768_entry,H10.r134w131072_entry,H10.r135w131072_entry,H10.r136w32_entry,H10.r137w32_entry,H10.r138w32_entry,H10.r141w32_entry,H10.r142w32_entry,H10.r143w32_entry,H10.r144w32_entry,H10.r147w32_entry,H10.r160w32768_entry,H10.r161w32768_entry,H10.r162w32768_entry,H10.r163w32768_entry,H10.r166w32_entry,H10.r167w32_entry,H10.r168w32_entry,H10.r171w32_entry,H10.r180w32768_entry,H10.r181w32768_entry,H10.r182w32768_entry,H10.r183w32768_entry,H10.r184w32_entry,H10.r185w32_entry,H10.r186w32_entry,H10.r189w32_entry]
def allEntries (j : Fin 196) : Entry :=
  if h : j.val<16 then entry ⟨j.val,h⟩ else extra ⟨j.val-16,by omega⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
