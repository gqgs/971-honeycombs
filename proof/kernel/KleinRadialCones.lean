import KleinCornerFans
import KleinDevelopment
import GeometricMotionFaces
import GeometricFlagRecovery
import SiteSolids

/-! Actual radial cones in the v1.0.1 Klein coordinate system, before
imposing either incidence or transitivity. The extremal-point and halfspace
proofs adapt GeometricFlagVertices, GeometricSharedCorners, GeometricFacetConvex,
GeometricFacetNeighborhood and GeometricSitePatches from that release. -/
namespace FreeInventory.Klein
open Census Census.Geometry Census.Geometry.Recovery Census.Projective Set Filter Topology
noncomputable section

/-- A uniquely maximizing point of a real affine functional. -/
def Peak (A : Cell) (x : Point) : Prop :=
  x ∈ A ∧ ∃ n : V, ∀ y ∈ A, y ≠ x → n.dot y.val < n.dot x.val

theorem Peak.transported {A : Cell} {x : Point} (h : Peak A x) (g : Motion) :
    Peak (g.toEquiv '' A) (g.toEquiv x) := by
  obtain ⟨mem,n,strict⟩ := h
  obtain ⟨m,b,weak,on⟩ := MetricHalfspace.affine_transport g n x
  refine ⟨mem_image_of_mem _ mem,m,?_⟩
  rintro _ ⟨y,hy,rfl⟩ neq
  have less := strict y hy (fun e => neq (congrArg g.toEquiv e))
  rw [(on x).mp rfl]
  exact lt_of_le_of_ne ((weak y).mp less.le) (fun eq => less.ne ((on y).mpr eq))

theorem Peak.restrict {A F : Cell} {x : Point} (h : Peak A x) (sub : F⊆A) (mem : x∈F) :
    Peak F x := ⟨mem,h.2.imp (fun _ hn y hy => hn y (sub hy))⟩

theorem seed_peak {k : Kind} {x : Point} (sx : seed k x) : Peak (solid k) x := by
  refine ⟨seedSolid sx,x.val,?_⟩
  intro y hy ne
  have a := (seedBounds k sx).1
  have b := (modelRadius k hy).1
  have sep : (x.val.x-y.val.x)^2+(x.val.y-y.val.y)^2+(x.val.z-y.val.z)^2 ≠ 0 := by
    rintro eq
    have ax : y.val.x=x.val.x := by nlinarith [sq_nonneg (x.val.y-y.val.y),sq_nonneg (x.val.z-y.val.z)]
    have ay : y.val.y=x.val.y := by nlinarith [sq_nonneg (x.val.x-y.val.x),sq_nonneg (x.val.z-y.val.z)]
    have az : y.val.z=x.val.z := by nlinarith [sq_nonneg (x.val.x-y.val.x),sq_nonneg (x.val.y-y.val.y)]
    exact ne (flat_inj (Prod.ext ax (Prod.ext ay az)))
  dsimp [V.dot] at a b ⊢
  have positive : 0 < (x.val.x-y.val.x)^2+(x.val.y-y.val.y)^2+(x.val.z-y.val.z)^2 :=
    lt_of_le_of_ne (by positivity) sep.symm
  nlinarith only [positive,a,b]

theorem corner_peak {A : Cell} {k : Kind} {x : Point} (cx : corner k A x) : Peak A x := by
  obtain ⟨g,copy,s,hs,rfl⟩ := cx
  rw [copy]
  exact (seed_peak hs).transported g

private def normal4 (n : V) (b : ℝ) : R4 := four n.x n.y n.z (-b)
private theorem eval (n : V) (b : ℝ) (p : Point) :
    linear (normal4 n b) (hom p.val)=n.dot p.val-b := by
  simp [linear,hom,normal4,four,V.dot,Fin.sum_univ_four,sub_eq_add_neg]

theorem peak_on_native_face {k : Kind} {F : Cell} {x : Point} (fac : face (solid k) F)
    (peak : Peak F x) : seed k x := by
  classical
  obtain ⟨_,_,n,b,sup,cut⟩ := fac
  obtain ⟨xin,m,strict⟩ := peak
  let S := {y : Point | seed k y}
  let T := {y : Point | y∈S ∧ linear (normal4 n b) (hom y.val)=0}
  have sub (y : Point) (hy : y∈T) : y∈F := by
    rw [cut]
    refine ⟨seedSolid hy.1,?_⟩
    have zero := hy.2
    rwa [eval,sub_eq_zero] at zero
  have active : x∈hull T := by
    have mem := xin
    rw [cut] at mem
    apply SiteSolids.exposed_vertices S (finiteModelSites k) (normal4 n b)
    · exact fun y hy => (eval n b y) ▸ sub_nonpos.mpr (sup y (seedSolid hy))
    · exact (solid_hull k) ▸ mem.1
    · rw [eval,mem.2,sub_self]
  have finite : T.Finite := (finiteModelSites k).subset fun _ hy => hy.1
  have nonempty : T.Nonempty := by
    by_contra! bad
    have h := active (normal4 ⟨0,0,0⟩ (-1)) (fun t ht => False.elim (bad ▸ ht : t ∈ (∅ : Cell)))
    rw [eval] at h; norm_num [V.dot] at h
  obtain ⟨y,hy,maximal⟩ := Set.exists_max_image T (fun t : Point => m.dot t.val) finite nonempty
  have bound := active (normal4 m (m.dot y.val)) (fun z hz =>
    (eval m (m.dot y.val) z) ▸ sub_nonpos.mpr (maximal z hz))
  rw [eval,sub_nonpos] at bound
  have same : y=x := by by_contra ne; exact (strict y (sub y hy) ne).not_ge bound
  exact same ▸ hy.1

theorem peak_on_face_corner {A F : Cell} {x : Point} {k : Kind} {g : Motion}
    (copy : modelCopy A k g) (faceF : face A F) (point : Peak F x) : corner k A x := by
  have p := point.transported g.inv
  have h := MetricHalfspace.face_image g.inv faceF
  change face (g.toEquiv.symm '' A) (g.toEquiv.symm '' F) at h
  rw [copy,g.toEquiv.symm_image_image] at h
  exact ⟨g,copy,g.toEquiv.symm x,peak_on_native_face h p,g.toEquiv.apply_symm_apply x⟩

theorem across_corner {A B F : Cell} {k j : Kind} {g : Motion} {x : Point}
    (old : corner k A x) (copy : modelCopy B j g) (f : face B F) (sub : F ⊆ A) (hx : x∈F) :
    corner j B x := peak_on_face_corner copy f ((corner_peak old).restrict sub hx)

theorem copy_convex {A : Cell} {k : Kind} {g : Motion} (copy : modelCopy A k g) :
    Convex ℝ (flat '' A) := by
  rw [copy]
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩ a b ha hb sum
  let w := a • flat (g.toEquiv x) + b • flat (g.toEquiv y)
  have material (p : Point) : flat p ∈ ball := (kleinEquiv p).property
  have inside : w ∈ ball := ballConvex (material _) (material _) ha hb sum
  let z := g.toEquiv.symm (kleinEquiv.symm ⟨w,inside⟩)
  have eq : flat (g.toEquiv z) = w := congrArg (fun p => flat p)
    (g.toEquiv.apply_symm_apply (kleinEquiv.symm ⟨w,inside⟩))
  refine ⟨g.toEquiv z,⟨z,?_,rfl⟩,eq⟩
  intro n limit bound
  have mix {m : V} {c : ℝ} (px : m.dot (g.toEquiv x).val ≤ c)
      (py : m.dot (g.toEquiv y).val ≤ c) : m.dot (g.toEquiv z).val ≤ c := by
    have line : m.dot (g.toEquiv z).val = a*m.dot (g.toEquiv x).val + b*m.dot (g.toEquiv y).val := by
      change m.dot (vec (flat (g.toEquiv z))) = _
      rw [eq]; dsimp [w,flat,vec,xyz,V.dot]; ring
    rw [line]
    calc
      _ ≤ a*c + b*c := add_le_add (mul_le_mul_of_nonneg_left px ha) (mul_le_mul_of_nonneg_left py hb)
      _ = c := by rw [← add_mul,sum,one_mul]
  rcases le_total (n.dot x.val) (n.dot y.val) with h|h
  · obtain ⟨m,c,all,_⟩ := MetricHalfspace.affine_transport g n y
    exact ((all z).mpr (mix ((all x).mp h) ((all y).mp le_rfl))).trans (hy n limit bound)
  · obtain ⟨m,c,all,_⟩ := MetricHalfspace.affine_transport g n x
    exact ((all z).mpr (mix ((all x).mp le_rfl) ((all y).mp h))).trans (hx n limit bound)

theorem compact_member {X : Family} (h : Palette X) {c : Cell} (hc : c∈X) : IsCompact c := by
  obtain ⟨k,g,copy⟩ := h.models c hc
  rw [copy]
  exact (compactSolid k).image g.continuous

theorem incident_neighborhood {X : Family} (data : Palette X) (x : Point) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ B ∈ X, y ∈ B → x ∈ B := by
  classical
  let R := coshSq origin x + 1
  let cells : Set Cell := {B | B ∈ X ∧ ∃ y ∈ B, coshSq origin y ≤ R}
  let omitted := ((data.locallyFinite R).toFinset).filter (fun B => x ∉ B)
  let U := {y : Point | coshSq origin y < R} ∩ ⋂ B ∈ omitted, Bᶜ
  have cut : {y : Point | coshSq origin y < R} ∈ 𝓝 x :=
    (isOpen_lt (continuousCosh origin) continuous_const).mem_nhds (by dsimp [R]; linarith)
  have avoid : (⋂ B ∈ omitted, Bᶜ) ∈ 𝓝 x := by
    apply Filter.biInter_mem omitted.finite_toSet |>.mpr
    intro B hB
    obtain ⟨h,n⟩ := Finset.mem_filter.mp hB
    have hc : B ∈ cells := (data.locallyFinite R).mem_toFinset.mp h
    exact (compact_member data hc.1).isClosed.isOpen_compl.mem_nhds n
  refine ⟨U,inter_mem cut avoid,?_⟩
  intro y hy B hb hby
  by_contra no
  have c : B ∈ cells := ⟨hb,y,hby,hy.1.le⟩
  have b : B ∈ omitted := Finset.mem_filter.mpr ⟨(data.locallyFinite R).mem_toFinset.mpr c,no⟩
  exact (mem_iInter₂.mp hy.2 B b) hby

theorem material_cell_at_site {X : Family} (h : Palette X) {o : Point} (ho : site X o) {B : Cell}
    (hb : B ∈ X) (ob : o∈B) : ∃ k, corner k B o := by
  obtain ⟨A,ha,k,oa⟩ := ho
  by_cases eq : A=B
  · exact ⟨k,eq ▸ oa⟩
  obtain ⟨j,g,copy⟩ := h.models B hb
  have contact : o∈A∩B := ⟨(corner_peak oa).1,ob⟩
  have faces := (h.faceToFace A ha B hb eq).resolve_left (show (A∩B).Nonempty from ⟨o,contact⟩).ne_empty
  exact ⟨j,across_corner oa copy faces.2 inter_subset_left contact⟩

private theorem positive_near {S : Set ℝ} (h : S∈𝓝 (0:ℝ)) : ∃ t∈S, 0<t := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨r/2,sub (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)]; linarith),by linarith⟩


def radial (o : Point) (c : Cell) : Set Triple :=
  {v | ∃ t : ℝ, 0<t ∧ flat o+t • v ∈ flat '' c}

theorem radial_cover {X : Family} (h : Palette X) {o : Point} (ho : site X o) (v : Triple) :
    ∃ f : FreeInventory.AtSite X o, v∈radial o f.2.val := by
  obtain ⟨S,sh,loc⟩ := incident_neighborhood h o
  have op : IsOpenMap flat := ballOpen.isOpenMap_subtype_val.comp coordinateHomeomorph.isOpenMap
  have nh := (op _ isOpen_interior).mem_nhds (mem_image_of_mem flat (mem_interior_iff_mem_nhds.mpr sh))
  have ct : Continuous (fun t : ℝ => flat o+t • v) := by fun_prop
  have pulled : (fun t : ℝ => flat o+t • v) ⁻¹' (flat '' interior S) ∈ 𝓝 (0:ℝ) :=
    ct.continuousAt (by simpa using nh)
  obtain ⟨t,⟨p,hp,hz⟩,ht⟩ := positive_near pulled
  obtain ⟨a,ha,pa⟩ := h.covers p
  obtain ⟨k,co⟩ := material_cell_at_site h ho ha (loc p (interior_subset hp) a ha pa)
  exact ⟨⟨k,a,ha,co⟩,t,ht,p,pa,hz⟩

theorem shorter {o : Point} {c : Cell} (conv : Convex ℝ (flat '' c)) (base : o∈c)
    {s t : ℝ} (sp : 0<s) (st : s≤t) {v : Triple} (hv : flat o+t • v∈flat '' c) :
    flat o+s • v∈flat '' c := by
  have tp := sp.trans_le st
  have le : s/t≤1 := (div_le_one tp).mpr st
  have m := conv (mem_image_of_mem flat base) hv (sub_nonneg.mpr le) (div_nonneg sp.le tp.le)
    (show (1-s/t)+s/t=1 by ring)
  have e : (1-s/t) • flat o + (s/t) • (flat o+t • v)=flat o+s • v := by
    rw [smul_add,smul_smul,div_mul_cancel₀ s tp.ne',←add_assoc,←add_smul,sub_add_cancel,one_smul]
  exact e ▸ m

private def dotLinear (n : V) : Triple →ₗ[ℝ] ℝ where
  toFun v := n.x*v.1+n.y*v.2.1+n.z*v.2.2
  map_add' a b := by dsimp; ring
  map_smul' a b := by dsimp; ring

private theorem distinct {X : Family} {o : Point} {a b : FreeInventory.AtSite X o} (hne : a≠b) : a.2.val≠b.2.val := by
  intro h
  obtain ⟨g,copy,_,_⟩ := a.2.property.2
  have same := ((intrinsicCorners (h ▸ copy) b.1 o).mp b.2.property.2).1
  rcases a with ⟨i,A⟩; rcases b with ⟨j,B⟩
  change j=i at same
  subst j
  exact hne (congrArg (Sigma.mk i) (Subtype.ext h))

theorem radial_face {X : Family} (h : Palette X) {o : Point} {a b : FreeInventory.AtSite X o} (ne : a≠b) :
    ∃ l : Triple →ₗ[ℝ] ℝ, (∃ z, l z≠0) ∧ (∀ v∈radial o a.2.val, l v≤0) ∧
      radial o a.2.val ∩ radial o b.2.val = {v∈radial o a.2.val | l v=0} := by
  have ca := (corner_peak a.2.property.2).1
  have cb := (corner_peak b.2.property.2).1
  have meet : (a.2.val ∩ b.2.val).Nonempty := ⟨o,ca,cb⟩
  obtain ⟨faceA,_⟩ := (h.faceToFace _ a.2.property.1 _ b.2.property.1 (distinct ne)).resolve_left meet.ne_empty
  obtain ⟨_,proper,n,B,weak,cut⟩ := faceA
  let l := dotLinear n
  have root : l (flat o)=B := ((Set.ext_iff.mp cut o).mp ⟨ca,cb⟩).2
  obtain ⟨x,hx,off⟩ : ∃ x∈a.2.val, n.dot x.val≠B := by
    by_contra! bad
    exact proper (cut.trans (Set.Subset.antisymm (fun _ h => h.1) (fun z h => ⟨h,bad z h⟩)))
  refine ⟨l,⟨flat x-flat o,?_⟩,?_,?_⟩
  · rw [map_sub,sub_ne_zero]; exact fun eq => off (eq.trans root)
  · rintro v ⟨t,tp,p,pc,eq⟩
    have w : l (flat p)≤B := weak p pc
    rw [eq,map_add,map_smul,root] at w
    change B+t*l v≤B at w
    by_contra! bad; linarith only [w,mul_pos tp bad]
  · ext v; constructor
    · rintro ⟨av,bv⟩
      refine ⟨av,?_⟩
      obtain ⟨s,sp,sv⟩ := av
      obtain ⟨t,tp,tv⟩ := bv
      let r := min s t
      have rp : 0<r := lt_min sp tp
      obtain ⟨_,ga,AC⟩ := h.models _ a.2.property.1
      obtain ⟨_,gb,BC⟩ := h.models _ b.2.property.1
      obtain ⟨p,pa,ep⟩ := shorter (copy_convex AC) ca rp (min_le_left _ _) sv
      obtain ⟨q,qb,eq⟩ := shorter (copy_convex BC) cb rp (min_le_right _ _) tv
      have pq := flat_inj (ep.trans eq.symm)
      have on : l (flat p)=B := ((Set.ext_iff.mp cut p).mp ⟨pa,pq ▸ qb⟩).2
      rw [ep,map_add,map_smul,root] at on
      change B+r*l v=B at on
      exact (mul_eq_zero.mp (show r*l v=0 by linarith only [on])).resolve_left rp.ne'
    · rintro ⟨av,zero⟩
      refine ⟨av,?_⟩
      obtain ⟨t,tp,p,pa,eq⟩ := av
      have on : l (flat p)=B := by rw [eq,map_add,map_smul,zero,smul_zero,add_zero,root]
      exact ⟨t,tp,p,((Set.ext_iff.mp cut p).mpr ⟨pa,on⟩).2,eq⟩

#print axioms material_cell_at_site
#print axioms radial_cover
#print axioms radial_face
end
end FreeInventory.Klein
