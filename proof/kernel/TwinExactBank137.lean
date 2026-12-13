import NativeIndependentSelections
import TwinRow137Geometry
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.R137.Bank
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def apart (j k : Item) := (positiveSupport j &&& positiveSupport k)==0
theorem clash : ∀ j k,apart j k=false → ∃ a,support j a=true ∧ support k a=true := by decide +kernel
def perm (i : Setting) : Setting := ⟨(Fields.digit 10 0xbb0acd310ca304d6f2bd2707d7b31d330dd6325d1b01c6f1ccb73e4fd09c8722ccf435110fc5716c9f394e903d4718d4b19d6b2ad8d3bd913cd2306d531ed571fd7730d9740d9b41d2f0cd3b12d3f13d5f24d8336d8737d1700db92e429724d1105a928411825b15b4ad4941d845c15e4c54c435805a158495464057ac756ecbd3fc2d7ec8d72cd544c4576c5d6aca53ac1588de35346982db35c4b164cf54a4218adf35648184dc35f4c9675094d43986dd35045180da359499624e1474096f4bf0bdcd35c476b4a705e0d6d5732cd2b08e157157f32d370ee056956726d1f02de71b5e91c5ed1ddb72d4f73ec257dc857e4897f48f71ccd42d0f0f5d7155d9165dd17da7274e339c0d87ddf51461885e152465895e553c6b81daf5a4a962ced63cf14841989def544798a5f15547d8b5f556c8383dbf5d4c165501665054b43185dcf4e449865d14f44d875d550c537fd9f57491604d9614dd45401a2cba90c2aa5cd293c429fca28dc12b956ea14aeb05268f41ebad7aa44c6b1d3292436b7d629e496aed1a8c4069946e99c72a24b6aa8f8ab0fc904269c4869cc8aa54cead10cad9109343e9645696c5a9f49ea80e4a88e88d40eb454697c62b4d4a98466b8d6aa0caabd18ca94eebd990a9cf2afd228ec1ab5d529ac7ab65569b47eba576a3cc2be596abd02bed9aac506b152e91c32b2d3a94c4ab353e9544eb755e9dc92bbd82a6cdabc586a74deae5168bc02c29b8a28b890828c49c8a58d093840c09a89f8a08d810cca08c19b0b916ca10acb01248f01ccda10c39c0ba978a40c4b193092034cba00bf9a0b79609e094ae9188c004c8dea9a074c2dbaa30bcab4fe9102ccadfa9d08cc4dcaa60d4add1294044c6dda9705cc0daaa00a4a8cea8e014cfe22c7de2b514c98868cce0ac1db2b9970a18b0bdd92aa0f4b09288f820d0e2ac9df2b69589b880cde12c3dc2bb17ca48c8bf19cac908b213492838cee1ac5dd2b394095850cbe02bfda2b81649e898bc988a78e0af11c8c808c31bca34be9142ec51cca64d694446c11aca04a68e416cd20cc21b4b9d72a1cb2b0d2a8fc22ce214c41c4bb57ea4ccab253692c3acc204c01a4b85669ec9aaf51e8cc0ac85e69906cc89e899870c91ec9a476c25b6a20b4aa4f6aacfa90024ca5f69c084ca9f89c888cb1fc9d48ec45c6a50ccacd0aad50e9303cc65d696054c69d896858c71dc9745ec05a69f09ca7ce2a84e68d00ccf61ec75deb414497860cfa20c79e0b494898064d0224c81e4b554e98c6acc606c15aeb8968a08a8bcd8aa90ecbd58ea98f0af9208e818d0626c95eeb59509a878d0a28c99f0b61549b07cd122cca1f4b6d5a9bc82cd60ec35beba174a38c0be194ab900be998ac104b112c91830ce616c55ceb293894848cea18c59d0b313c9504ccf21cc61d4b3d4295c52cb5febf59eb715c9d890bb980a68d8bc184a70dcae1148b800 i.val)%837,Nat.mod_lt _ (by decide)⟩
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
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.R137.Bank
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.R137.Bank.all_masks
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.R137.Bank.complete
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.R137.Bank.word_order
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.R137.Bank.exactCover
