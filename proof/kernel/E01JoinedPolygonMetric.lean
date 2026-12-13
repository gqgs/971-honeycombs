import E01JoinedFacetSections
namespace SquareHex.MixedMoves.Marked.NativeWalls.Prototypes
open Set Real Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Klein FreeInventory.Variable FreeInventory.Variable.Polygon KleinFans Template Internal Canonical
open SquareHex.RootCodes SquareHex.NativeSites.Physical SquareHex.NativeWall MaterialCloud
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
noncomputable section
def kind (t : I4) : FaceLabel := if t=1 then .hex else .quad
abbrev N (t : I4) := order (kind t)
private theorem positiveN : ∀ t : I4,0<N t := by decide
def slot (t : I4) (i : ℤ) : Fin (N t) := ⟨(i%(N t:ℤ)).toNat,by
  have pos : 0<(N t:ℤ) := by exact_mod_cast positiveN t
  have h:=Int.emod_lt_of_pos i pos;omega⟩
private theorem slot_val (t : I4) (i : ℤ) : ((slot t i).val:ℤ)=i%(N t:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (positiveN t).ne'))
private theorem slot_sub (t : I4) (i j : ℤ) : slot t (((slot t j).val:ℤ)-(slot t i).val)=slot t (j-i) := by
  apply Fin.ext
  rw [slot_val,slot_val]
  change ((j%_ - i%_)%_).toNat=((j-i)%_).toNat
  rw [←Int.sub_emod]
def codeV (t : I4) (i : Fin (N t)) : SquareHex.RootCodes.Z3 := (if t=0 then
    [(-1,-1,-1),(1,-1,-1),(1,1,-1),(-1,1,-1)] else if t=1 then
    [(-2,-2,-1),(0,-2,-1),(2,0,-1),(2,2,-1),(0,2,-1),(-2,0,-1)] else
    [(-2,-2,-1),(0,-2,-1),(0,-2,1),(-2,-2,1)] : List SquareHex.RootCodes.Z3)[i.val]!
def idx (t : I4) (i : Fin (N t)) : ModelIndex (shape t) :=
  ⟨codeV t i,(by decide +kernel : ∀ t i,codeV t i∈modelVertices (shape t)) t i⟩
theorem on_plane : ∀ t (p : ModelIndex (shape t)),baryCoeffs t p.val 3=0 ↔ ∃ i,p=idx t i := by decide +kernel
def cosineCode (t : I4) (i : Fin (N t)) : ℤ := (if t=1 then [2,1,-1,-2,-1,1] else [2,0,-2,0] : List ℤ)[i.val]!
theorem distance_code : ∀ t (i j : Fin (N t)),
    let d:=codeV t i-codeV t j
    ip (gram (shape t)) d d=(if t=1 then 8 else 4)*(2-cosineCode t (slot t ((j.val:ℤ)-i.val))) := by decide +kernel

private theorem cos_cycle (t : I4) (k : Fin (N t)) :
    2*cos (2*π*(k.val:ℝ)/(N t:ℝ))=(cosineCode t k:ℝ) := by
  have h1 : cos (2*π/3)= -(1/2:ℝ) := by
    rw [show 2*π/3=π-π/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  have h2 : cos (4*π/3)= -(1/2:ℝ) := by
    rw [show 4*π/3=π/3+π by ring,Real.cos_add_pi,Real.cos_pi_div_three]
  have h3 : cos (5*π/3)= (1/2:ℝ) := by
    rw [show 5*π/3=2*π-π/3 by ring,Real.cos_two_pi_sub,Real.cos_pi_div_three]
  have h4 : cos (3*π/2)=0 := by
    rw [show 3*π/2=π/2+π by ring,Real.cos_add_pi,Real.cos_pi_div_two,neg_zero]
  fin_cases t <;> fin_cases k
  · calc
      _=2*cos (0) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order]
      _=_ := by rw [Real.cos_zero];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (π/2) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [Real.cos_pi_div_two];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (π) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [Real.cos_pi];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (3*π/2) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [h4];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (0) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order]
      _=_ := by rw [Real.cos_zero];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (π/3) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [Real.cos_pi_div_three];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (2*π/3) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [h1];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (π) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [Real.cos_pi];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (4*π/3) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [h2];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (5*π/3) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [h3];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (0) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order]
      _=_ := by rw [Real.cos_zero];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (π/2) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [Real.cos_pi_div_two];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (π) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [Real.cos_pi];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (3*π/2) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [h4];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (0) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order]
      _=_ := by rw [Real.cos_zero];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (π/2) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [Real.cos_pi_div_two];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (π) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [Real.cos_pi];norm_num [cosineCode,kind,N,order]
  · calc
      _=2*cos (3*π/2) := by apply congrArg (fun u:ℝ=>2*cos u);norm_num [N,kind,order];ring
      _=_ := by rw [h4];norm_num [cosineCode,kind,N,order]

private theorem reduced_cos (t : I4) (k : ℤ) :
    cos (2*π*(k:ℝ)/(N t:ℝ))=cos (2*π*((slot t k).val:ℝ)/(N t:ℝ)) := by
  let n : ℤ:=N t
  have eq : ((slot t k).val:ℝ)+(N t:ℝ)*((k/n:ℤ):ℝ)=(k:ℝ) := by
    exact_mod_cast (show ((slot t k).val:ℤ)+n*(k/n)=k by rw [slot_val];exact Int.emod_add_mul_ediv ..)
  rw [show 2*π*(k:ℝ)/(N t:ℝ)=2*π*((slot t k).val:ℝ)/(N t:ℝ)+((k/n:ℤ):ℝ)*(2*π) by
    have ne : (N t:ℝ)≠0 := by exact_mod_cast (positiveN t).ne'
    calc
      _=2*π*(((slot t k).val:ℝ)+(N t:ℝ)*((k/n:ℤ):ℝ))/(N t:ℝ) := congrArg (fun z=>2*π*z/(N t:ℝ)) eq.symm
      _=_ := by field_simp,Real.cos_add_int_mul_two_pi]

variable {S : Type*} {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
def vertex (x : FlagLabel T s ok) (i : ℤ) := siteAt x (idx _ (slot _ i))

theorem metric (x : FlagLabel T s ok) (i j : ℤ) :
    pairing (vertex x i) (vertex x j)=radialSq (kind (T.tag x.val.1)) (length b)-
      (radialSq (kind (T.tag x.val.1)) (length b)-1)*cos (angular (kind (T.tag x.val.1)) i j) := by
  let t:=T.tag x.val.1
  let n:=slot t (j-i)
  have a : sides (kind t)=(N t:ℝ) := by by_cases h : t=1 <;> simp [N,kind,order,sides,h]
  have ct : 2*cos (angular (kind t) i j)=(cosineCode t n:ℝ) := by
    unfold angular
    rw [a,reduced_cos];exact cos_cycle t n
  rw [vertex,vertex,siteAt,siteAt,pairing_motion,prototype_metric (edge_positive b)]
  have dist:=distance_code t (slot t i) (slot t j)
  dsimp only at dist;rw [slot_sub] at dist
  change 1+(length b-1)/8*(ip (gram (shape t)) (codeV t (slot t i)-codeV t (slot t j)) (codeV t (slot t i)-codeV t (slot t j)):ℝ)=_
  rw [dist]
  change _=radialSq (kind t) (length b)-(radialSq (kind t) (length b)-1)*cos (angular (kind t) i j)
  by_cases h : t=1
  · have rad : radialSq (kind t) (length b)=2*length b-1 := by simp [kind,h,radialSq]
    rw [if_pos h,rad];push_cast;rw [←ct];ring
  · have rad : radialSq (kind t) (length b)=length b := by simp [kind,h,radialSq]
    rw [if_neg h,rad];push_cast;rw [←ct];ring

end
end SquareHex.MixedMoves.Marked.NativeWalls.Prototypes
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.Prototypes.on_plane
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.Prototypes.distance_code
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.Prototypes.metric
