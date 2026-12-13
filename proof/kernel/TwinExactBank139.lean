import NativeIndependentSelections
import TwinRow139Geometry
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.R139.Bank
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def apart (j k : Item) := (positiveSupport j &&& positiveSupport k)==0
theorem clash : ∀ j k,apart j k=false → ∃ a,support j a=true ∧ support k a=true := by decide +kernel
def perm (i : Setting) : Setting := ⟨(Fields.digit 10 0x2b10c1349c1f4cc3746c073e46f4348739457634ef51c6365d0354c7b60cdb4ec4b1cc8b16d4b19d571fd3f13cb72ecfd09ccf34d110fc9f28ce903d6b2ad6f2bd913cd2306d7730d7b31d9b41d2f0cd5f24d6325d8737d1700dbd0bdcd11dad05e0d6d52b08e15715370ee056951f02db90a5c9105a9046096c52507611705310d60168519015e73dc6d7dd0b215d738c5587ddf62ced5146189def655015447985dcf604d94e4496ecbd2fc2d72cd535c456aca529c1582db35c4b15ccb34a42184dc35f4c95fccb4d43980da35949959c9b474097acff1d5fb44c8d76ceb1762378d933d54d1a62b7cd9d425592061b74d8938541145e91c5f9225d91662178549196297c5551f6197453d135ed1ddfd23ddd17e257954f1ae2d7d55b20e1d7554314db72d4b93ec2571ccd3450f0f5a7274a139c0d81daf5a4a95b4ad63cf14841983dbf5d4c15e4c5665054b4317fd9f5749158495614dd4540190c2a93c428dc12b05268f41eb1d3292436aed1a8c406aa8f89946ead10c9c486a80e496456bd18ca94eeb454697c62be596abd02b5d529ac7abbd82a6cdab2d3a94c4a99c729cc8a96c5ab4d4a98466b65569b47eb353e9544ea24b6a2cbaab0fc90426a54cea5cd2ad9109343e9f49e9fca2a88e88d40eb8d6aa0caab956ea14aebd990a9cf2afd228ec1aba576a3cc2bad7aa44c6bed9aac506b152e91c32b755e9dc92b7d629e496bc586a74deae5168bc02c31bc9142ec51cc94446c11ac8e416cd20cc21b4b0d2a8fc22ce214c41c4b253692c3acc204c01a4af51e8cc0ac29b890828c49c893840c09a88d810cca08c19b0b01248f01ccda10c39c0b193092034cba00bf9a0ae9188c004c85e6aa4f69906cca5f6acd0a9c084c65d6a7ce296054cf61ec75debcd8aa90ecb414497860d0626c95eebe194ab900b59509a878ce616c55cebb980a68d8b293894848c2dbaa30bca34be9102cc4dcaa60d4a64d694044c0daaa00a4a04a68e014cce0ac1db2b9970a18b0b9d72a1cb2b09288f820cde12c3dc2bb17ca48c8bb57ea4ccab213492838cbe02bfda2b81649e898b85669ec9aaf11c8c808c8deaab4fe9a074cadfaadd129d08cc6ddaa8cea9705ccfe22c7de2bdd92aa0f4b514c98868d0e2ac9df2bf19cac908b69589b880cee1ac5dd2bc988a78e0b394095850c89e899870ca9f89c888c69d896858cfa20c79e0b494898064d0a28c99f0b61549b07ccea18c59d0b313c9504cc91ec9a476cb1fc9d48ec71dc9745ed0224c81e4b554e98c6ad122cca1f4b6d5a9bc82cf21cc61d4b3d4295c52c25b6a20b4a28b8aacfa90024c45c6a50cca58d0ad50e9303cc05a69f09c9f8a0a84e68d00ccc606c15aeb8968a08a8b916ca10acbd58ea98f0af9208e818cd60ec35beba174a38c0ba978a40c4be998ac104b112c91830cb5febf59eb715c9d890b79609e094bc184a70dcae1148b800 i.val)%837,Nat.mod_lt _ (by decide)⟩
theorem all_masks : (NativeBank.independentLists apart (List.finRange 17)).map NativeBank.bits=(List.finRange 837).map (selection ∘ perm) := by decide +kernel
theorem complete (q : Item→Bool) (ok : NativeBank.Compatible support q) : ∃ i : Setting,choose i=q := by
  have sep (j k : Item) (ne : j≠k) (hj : q j=true) (hk : q k=true) : apart j k=true := by
    cases e : apart j k with
    | true=>rfl
    | false=>obtain ⟨a,x,y⟩:=clash j k e;exact False.elim (ne (ok a j k hj hk x y))
  let js:=(List.finRange 17).filter q
  have listed : js∈NativeBank.independentLists apart (List.finRange 17):=NativeBank.filtered_mem sep _ (List.nodup_finRange _)
  have hit:=List.mem_map_of_mem (f:=NativeBank.bits) listed
  rw [all_masks] at hit;obtain ⟨n,_,eq⟩:=List.mem_map.mp hit
  refine ⟨perm n,?_⟩;funext j;apply Bool.eq_iff_iff.mpr
  change (selection (perm n)).testBit j.val=true ↔ _
  change selection (perm n)=NativeBank.bits js at eq;rw [eq,NativeBank.bits_mem];simp [js,List.mem_finRange]
theorem word_order : StrictMono word := Fin.strictMono_iff_lt_succ.mpr (by decide +kernel : ∀ k : Fin 836,word k.castSucc<word k.succ)
theorem choose_inj : Function.Injective choose := by
  intro i j eq;apply word_order.injective
  rw [←(correct_i i).2,←(correct_i j).2]
  exact congrArg (fun q=>Packing.wordUnion q itemWord (List.finRange 17)) eq
theorem exactCover (P : Atom⊕Item→Bool) : NativeBank.Good support P ↔ ∃! i : Setting,NativeBank.expand support (choose i)=P := by
  constructor
  · intro h;obtain ⟨i,eq⟩:=complete _ (NativeBank.disjoint_of_cover h)
    refine ⟨i,(congrArg (NativeBank.expand support) eq).trans (NativeBank.forced h),?_⟩
    intro j hj;apply choose_inj;exact (congrArg NativeBank.positive hj).trans eq.symm
  · rintro ⟨i,rfl,_⟩;exact NativeBank.cover_of_disjoint (compatible i)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.R139.Bank
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.R139.Bank.all_masks
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.R139.Bank.complete
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.R139.Bank.word_order
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.R139.Bank.exactCover
