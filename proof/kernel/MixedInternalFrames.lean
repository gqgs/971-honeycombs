import MixedCloudMotions

/-! Internal galleries of a cube or hexagonal prism. Four ordered material
sites determine a flag placement. All legal image quadruples are covered by
a finite parent tree, checked against the actual measured side motions. -/
namespace SquareHex.MixedMoves.Internal
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation
open SquareHex.NativeSites SquareHex.RootCodes FreeInventory.Variable.Polygon KleinFans
open Material
noncomputable section

abbrev Vector3 := SquareHex.RootCodes.Z3
def distCode (k : Shape) (v w : Vector3) := ip (gram k) (v-w) (v-w)
structure FrameCode where
  tag : I4
  points : I4→Vector3
  deriving DecidableEq

def standard (t : I4) : FrameCode := ⟨t,siteCode t⟩
def width (t : I4) (i j : I4) := distCode (shape t) (siteCode t i) (siteCode t j)
def metricFits (k : Shape) (f : FrameCode) := ∀ i j,distCode k (f.points i) (f.points j)=width f.tag i j
instance (k) (f) : Decidable (metricFits k f) := by unfold metricFits; infer_instance
theorem near_sites : ∀ t i : I4,i≠0 → width t 0 i=8 := by decide

def near (k : Shape) (a : Vector3) := (modelVertices k).filter (fun x=>distCode k a x=8)
def alternatives (k : Shape) (a : Vector3) (t : I4) : Finset FrameCode :=
  (near k a).biUnion fun v=>(near k a).biUnion fun w=>
    ((near k a).image fun z=>FrameCode.mk t ![a,v,w,z]).filter (metricFits k)

theorem alternatives_complete {k t} {f : I4→Vector3} (mem : ∀ j,f j∈modelVertices k)
    (fits : metricFits k ⟨t,f⟩) : FrameCode.mk t f∈alternatives k (f 0) t := by
  have isNear (j : I4) (ne : j≠0) : f j∈near k (f 0) :=
    Finset.mem_filter.mpr ⟨mem j,(fits 0 j).trans (near_sites t j ne)⟩
  apply Finset.mem_biUnion.mpr; refine ⟨f 1,isNear 1 (by decide),?_⟩
  apply Finset.mem_biUnion.mpr; refine ⟨f 2,isNear 2 (by decide),Finset.mem_filter.mpr ⟨?_,fits⟩⟩
  apply Finset.mem_image.mpr; refine ⟨f 3,isNear 3 (by decide),?_⟩
  congr 1; funext j; fin_cases j <;> rfl

def zcoeff (e : Fin 22) (j i : I4) : ℤ := ((shortMove e).cols j i).1
theorem internal_coeff (b : Bool) (e : Fin 22) (h : (shortMove e).rank≠3) (i j : I4) :
    coeff b e i j=(zcoeff e j i : ℝ) := by
  have checked : ∀ b e,(shortMove e).rank≠3 → (reads b e).den=1 ∧
      ∀ i j,(reads b e).cols j i=(zcoeff e j i,0) := by decide
  obtain ⟨den,col⟩ := checked b e h
  simp [coeff,den,col,zval]

theorem internal_unique : ∀ b e k,(shortMove e).rank≠3 →
    (reads b k).src=(shortMove e).src → (reads b k).rank=(shortMove e).rank → k=e := by decide
theorem internal_types : ∀ b e,(shortMove e).rank≠3 → (reads b e).dst=(shortMove e).dst := by decide

def RowStep (x y : FrameCode) (e : Fin 22) :=
  (shortMove e).rank≠3 ∧ (shortMove e).src=x.tag ∧ (shortMove e).dst=y.tag ∧
  ∀ j l, (∑ i,zcoeff e j i*homogeneous (x.points i) l)=homogeneous (y.points j) l
instance (x y e) : Decidable (RowStep x y e) := by unfold RowStep; infer_instance

structure Bank (n : ℕ) where
  start : I4
  row : Fin n→FrameCode
  prev : Fin n→Fin n
  edge : Fin n→Fin 22
  first : Fin n

structure Checked {n : ℕ} (T : Bank n) : Prop where
  root : T.row T.first=standard T.start
  paths : ∀ j,j≠T.first → (T.prev j).val<j.val ∧ RowStep (T.row (T.prev j)) (T.row j) (T.edge j)
  allFrames : ∀ a∈modelVertices (shape T.start),∀ t,alternatives (shape T.start) a t⊆Finset.univ.image T.row

private theorem sum_lifts {k} (q : ℝ) {x y : FrameCode} {e} (step : RowStep x y e) (j) :
    combine (fun i=>(zcoeff e j i:ℝ)) (fun i=>materialLift k q (x.points i))=materialLift k q (y.points j) := by
  unfold materialLift combine
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [←Finset.sum_smul]
  congr 1
  exact_mod_cast step.2.2.2 j l

variable {S : Type*} {b : Bool} {V : Table S} {s : S} {ok : Valid b V}
abbrev placedSite (x : Marked.FlagLabel V s ok) (i : I4) :=
  (representation.motion x.val.2).toEquiv (site b (V.tag x.val.1) i)
def Fits (k : Shape) (g : GroupOfMotions) (f : FrameCode) (x : Marked.FlagLabel V s ok) :=
  V.tag x.val.1=f.tag ∧ ∀ i,unitLift (placedSite x i)=motionLift (representation.motion g) (materialLift k (length b) (f.points i))

theorem fits_start (x : Marked.FlagLabel V s ok) :
    Fits (shape (V.tag x.val.1)) x.val.2 (standard (V.tag x.val.1)) x := by
  refine ⟨rfl,fun i=>?_⟩
  rw [←motion_lift]; congr 1
  exact (Material.lifted _ _ ⟨_,_⟩).symm

theorem fits_next {k g f h e} {x : Marked.FlagLabel V s ok} (fit : Fits k g f x) (step : RowStep f h e) :
    Fits k g h ((registered b V s ok).cross x (shortMove e).rank) := by
  let r := (shortMove e).rank
  let a := code b V x.val.1 r
  have typ := ok x.val.1 r
  have eq : a=e := internal_unique b e a step.1 (typ.2.1.trans (fit.1.trans step.2.1.symm)) typ.2.2.1
  have dst := (internal_types b e step.1).trans step.2.2.1
  have dest : (reads b a).dst=h.tag := eq.symm ▸ dst
  refine ⟨typ.2.2.2.1.symm.trans dest,?_⟩
  intro j
  have measured := registered_steps b V s ok x r j
  change unitLift (placedSite ((registered b V s ok).cross x r) j)=motionLift (representation.motion x.val.2) (moved b a j) at measured
  rw [measured,eq]
  unfold moved
  rw [←sum_lifts (k:=k) (length b) step j]
  unfold combine
  simp only [map_sum,map_smul,internal_coeff b e step.1]
  apply Finset.sum_congr rfl; intro i _
  congr 1
  rw [show (reads b e).src=V.tag x.val.1 from by rw [←eq]; exact typ.2.1]
  simpa only [frame,motion_lift,placedSite] using fit.2 i

theorem realize {n : ℕ} {T : Bank n} (cert : Checked T) (x : Marked.FlagLabel V s ok)
    (root : V.tag x.val.1=T.start) (f : FrameCode)
    (mem : ∀ i,f.points i∈modelVertices (shape T.start)) (metric : metricFits (shape T.start) f) :
    ∃ y : Marked.FlagLabel V s ok,Fits (shape T.start) x.val.2 f y := by
  have alt := alternatives_complete mem metric
  obtain ⟨j,_,id⟩ := Finset.mem_image.mp (cert.allFrames _ (mem 0) _ alt)
  change T.row j=f at id
  rw [←id]
  have all (t : Fin n) : ∃ y : Marked.FlagLabel V s ok,Fits (shape T.start) x.val.2 (T.row t) y := by
    induction t using WellFounded.induction (measure (fun v : Fin n=>v.val)).wf with
    | h j ih =>
      by_cases base : j=T.first
      · rw [base,cert.root,←root]; exact ⟨x,fits_start x⟩
      · obtain ⟨lt,st⟩ := cert.paths j base
        obtain ⟨y,fit⟩ := ih (T.prev j) lt
        exact ⟨_,fits_next fit st⟩
  exact all j

end
end SquareHex.MixedMoves.Internal
#print axioms SquareHex.MixedMoves.Internal.alternatives_complete
#print axioms SquareHex.MixedMoves.Internal.fits_next
#print axioms SquareHex.MixedMoves.Internal.realize
