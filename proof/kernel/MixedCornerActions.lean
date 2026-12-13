import MixedWholeSpace

/-! Physical incidence, returns and marks of the developed chamber system.
The return group is the subgroup specified by the record. -/
namespace SquareHex.MixedMoves.KleinFans
open Census Census.Projective Census.Geometry Census.Geometry.Orientation Census.PieceGluing
open FreeInventory.Variable.Polygon SquareHex.NativeSites Set Template
noncomputable section

def sourcePoint (b : Bool) (t d : I4) : Point := (actual_rays b t d).choose
theorem source_scale (b : Bool) (t d : I4) : ∃ a : ℝ,0<a ∧
    Panels.ray b t d=a • unitLift (sourcePoint b t d) := (actual_rays b t d).choose_spec

theorem normalized_lift (p : Point) {a : ℝ} (pos : 0<a) :
    Tetra.normalize (a • unitLift p)=flat p := by
  simp [Tetra.normalize,flat,xyz,unitLift,hom,four,Pi.smul_apply,smul_eq_mul]
  constructor <;> first | (constructor <;> field_simp [pos.ne',(radius_pos p).ne']) | field_simp [pos.ne',(radius_pos p).ne']

theorem material_vertex (b : Bool) (t : I4) : sourcePoint b t 0=site b t 0 := by
  obtain ⟨a,ha,eq⟩ := source_scale b t 0
  have raw : Panels.ray b t 0=unitLift (site b t 0) := by
    fin_cases t <;> simp [Panels.ray,Panels.weights,combine,Fin.sum_univ_four,frame]
  apply flat_inj
  rw [←normalized_lift _ ha,←eq,raw,←normalized_lift (site b t 0) (by norm_num : (0:ℝ)<1),one_smul]

variable {S : Type*} {b : Bool} {V : Table S} {root : S} {ok : Valid b V}
def corner (d : I4) (x : (registered b V root ok).Label) : Point :=
  (representation.motion x.val.2).toEquiv (sourcePoint b (V.tag x.val.1) d)

theorem corner_flat (d : I4) (x : (registered b V root ok).Label) :
    flat (corner d x)=Tetra.normalize ((atLabel x).ray d) := by
  obtain ⟨a,ha,eq⟩ := source_scale b (V.tag x.val.1) d
  change _=Tetra.normalize (linearPlacement x.val.2 (Panels.ray b (V.tag x.val.1) d))
  rw [eq,map_smul]
  change _=Tetra.normalize (a • motionLift _ (unitLift _))
  rw [motion_lift,normalized_lift _ ha]; rfl

theorem corner_inside (d : I4) (x : (registered b V root ok).Label) :
    corner d x∈(registered b V root ok).placed representation (chambers b V) x := by
  apply (domain_label _ _).mpr
  rw [corner_flat]
  exact (atLabel x).vertex_mem d

theorem corner_stay (d : I4) (x : (registered b V root ok).Label) (r : I4) (ne : r≠d) :
    corner d ((registered b V root ok).cross x r)=corner d x := by
  apply flat_inj
  rw [corner_flat,corner_flat,(contact x r).share d (Ne.symm ne)]

theorem corner_away (d : I4) (x : (registered b V root ok).Label) :
    corner d x∉(registered b V root ok).placed representation (chambers b V) ((registered b V root ok).cross x d) := by
  intro h
  have zero := (contact x d).on_plane ((domain_label _ _).mp (corner_inside d x)) ((domain_label _ _).mp h)
  rw [corner_flat,Tetra.at_normalize ((atLabel x).time d).ne',map_smul,(atLabel x).dual,if_pos rfl,smul_eq_mul] at zero
  exact (mul_ne_zero (inv_ne_zero ((atLabel x).time d).ne') (atLabel x).positive.ne') zero

theorem corner_action (d : I4) (h : (registered b V root ok).returns) (x : (registered b V root ok).Label) :
    corner d ((registered b V root ok).act h x)=(representation.motion h.val).toEquiv (corner d x) := rfl

variable [Finite S]
theorem physical_injective (packets : ∀ s r,Nonempty (Packet b V s r)) :
    Function.Injective (develop ((registered b V root ok).placed representation (chambers b V)) (registered b V root ok).adj) :=
  (whole_space b V root ok packets).injective

/-- A finite chart fiber computes the stabilizer of the actual ranked
point, even when the action on quotient states has fixed successors. -/
def stabilizer_fiber (packets : ∀ s r,Nonempty (Packet b V s r)) (d : I4)
    (x : (registered b V root ok).Label) (Q : Packet b V x.val.1 d) :
    {h : (registered b V root ok).returns // (representation.motion h.val).toEquiv (corner d x)=corner d x} ≃
      {t : Fin Q.size // Q.image t=x.val.1} := by
  cases Q with
  | mk n k T B checked separated image preserves back held start atState =>
    subst d
    let C := projected checked separated V root ok preserves back x start atState
    exact C.physicalStabilizer representation (chambers b V) (corner T.omitted) (corner_inside _)
      (corner_stay _) (corner_away _) (corner_action _) (physical_injective packets)

omit [Finite S] in
theorem transitive_at (d : I4) (x : (registered b V root ok).Label) (Q : Packet b V x.val.1 d)
    (onto : Function.Surjective Q.image) (y : (registered b V root ok).Label) :
    ∃ h : (registered b V root ok).returns,(representation.motion h.val).toEquiv (corner d x)=corner d y := by
  cases Q with
  | mk n k T B checked separated image preserves back held start atState =>
    subst d
    let C := projected checked separated V root ok preserves back x start atState
    exact C.vertex_transitive representation (corner T.omitted) (corner_stay _) (corner_action _)
      (fun z=>onto z.val.1) y

theorem ranked_marks {M : Type*} (packets : ∀ s r,Nonempty (Packet b V s r)) (d : I4) (fallback : M)
    (mark : S→M) (fixed : ∀ s r,r≠d → mark (V.next s r)=mark s) :
    ∃ color : Point→M,∀ x : (registered b V root ok).Label,color (corner d x)=mark x.val.1 :=
  (registered b V root ok).physical_marks (d:=d) fallback representation (chambers b V) (corner d)
    (corner_inside d) (corner_stay d) (corner_away d) (physical_injective packets) mark fixed

end
end SquareHex.MixedMoves.KleinFans
#print axioms SquareHex.MixedMoves.KleinFans.material_vertex
#print axioms SquareHex.MixedMoves.KleinFans.stabilizer_fiber
#print axioms SquareHex.MixedMoves.KleinFans.transitive_at
#print axioms SquareHex.MixedMoves.KleinFans.ranked_marks
