import FrontierPaletteLaw
import E08LegacyMaterialChecks
import E08SeedMaterialChecks
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Combined
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
abbrev U := Fin 64
def T : Table U := ⟨(fun i=>(#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3])[i.val]!),(fun i=>(#[![0,0,0,0],![1,2,3,1],![2,1,4,2],![3,5,1,3],![4,6,2,4],![7,3,6,5],![8,4,5,6],![5,11,8,7],![6,13,7,8],![9,12,10,9],![10,14,9,10],![11,7,15,11],![12,9,16,12],![13,8,17,13],![14,10,18,14],![15,17,11,47],![16,18,12,46],![17,15,13,62],![18,16,14,61],![19,19,34,19],![20,22,35,20],![21,23,36,21],![24,20,37,22],![25,21,38,23],![22,26,39,24],![23,27,40,25],![28,24,41,26],![29,25,42,27],![26,31,43,28],![27,33,44,29],![30,32,45,30],![31,28,46,31],![32,30,47,32],![33,29,48,33],![34,49,19,34],![35,50,20,35],![36,51,21,36],![39,52,22,37],![40,53,23,38],![37,54,24,39],![38,55,25,40],![43,56,26,41],![44,57,27,42],![41,58,28,43],![42,60,29,44],![45,59,30,45],![46,61,31,16],![47,62,32,15],![48,63,33,48],![49,34,49,49],![50,35,52,50],![51,36,53,51],![52,37,50,52],![53,38,51,53],![54,39,56,54],![55,40,57,55],![56,41,54,56],![57,42,55,57],![58,43,61,58],![59,45,62,59],![60,44,63,60],![61,46,58,18],![62,47,59,17],![63,48,60,63]])[i.val]!)⟩
def mask (a : U) := (0xe001c00000078000:Nat).testBit a.val
def part : U→Fin 3 := (fun i=>(#[0,0,0,0,0,0,0,0,0,2,2,0,2,0,2,0,2,0,2,0,2,1,2,1,2,1,2,1,2,1,0,2,0,1,0,2,1,2,1,2,1,2,1,2,1,0,2,0,1,0,2,1,2,1,2,1,2,1,2,0,1,2,0,1])[i.val]!)
theorem closed : ∀ a r,r≠3 ∨ mask a=true → part (T.next a r)=part a := by decide +kernel
def r0 : U→Fin 85 := (fun i=>(#[0,1,2,3,4,5,6,7,8,0,0,9,0,10,0,11,0,12,0,13,13,13,13,13,13,13,13,13,13,13,19,13,20,13,37,37,37,37,37,37,37,37,37,37,37,43,37,60,37,61,61,61,61,61,61,61,61,61,61,83,61,61,84,61])[i.val]!)
def map0 : InternalMap T Palette.T (slice part mask 0) Palette.mask := ⟨r0,by decide +kernel,by decide +kernel,by decide +kernel⟩
def r1 : U→Fin 22 := (fun i=>(#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,1,3,1,4,1,5,1,6,1,1,1,7,8,8,9,8,10,8,11,8,12,8,13,8,8,8,14,15,15,16,15,17,15,18,15,19,15,15,20,15,15,21])[i.val]!)
def map1 : InternalMap T LegacyMaterial.T (slice part mask 1) LegacyMaterial.mask := ⟨r1,by decide +kernel,by decide +kernel,by decide +kernel⟩
def r2 : U→Fin 28 := (fun i=>(#[0,0,0,0,0,0,0,0,0,1,2,0,3,0,4,0,5,0,6,7,8,7,9,7,10,7,11,7,12,7,7,13,7,7,14,15,14,16,14,17,14,18,14,19,14,14,20,14,14,21,22,21,23,21,24,21,25,21,26,21,21,27,21,21])[i.val]!)
def map2 : InternalMap T Seed.T (slice part mask 2) Seed.mask := ⟨r2,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem law : MaterialLaw T mask := by
  apply law_of_partition T mask part closed
  intro j;fin_cases j
  · exact Palette.law.pull map0
  · exact (law_of_points LegacyMaterial.arithmetic LegacyMaterial.closure LegacyMaterial.sections LegacyMaterial.spheres).pull map1
  · exact (law_of_points Seed.arithmetic Seed.closure Seed.sections Seed.spheres).pull map2
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Combined
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Combined.law
