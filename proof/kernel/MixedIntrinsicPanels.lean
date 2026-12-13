import MixedMarkedMotions

/-! The three material corners of any developed panel determine the two
incident chamber labels. This recovers rank continuation from incidence
in the physical Klein ball, without a proposed map of neighboring flags. -/
namespace SquareHex.MixedMoves.KleinFans
open Set Census Census.Geometry Census.Projective Census.Geometry.Orientation Census.PieceGluing
open FreeInventory.Variable.Polygon SquareHex.NativeSites Template
noncomputable section

namespace Tetra
private def weight (r j : I4) : ℝ := if j=r then 0 else 1
def panelProbe (D : Tetra) (r : I4) : R4 := combine (weight r) D.ray

theorem probe_time (D : Tetra) (r : I4) : 0<D.panelProbe r 3 := by
  fin_cases r <;> simp +decide [panelProbe,weight,combine,Fin.sum_univ_four] <;>
    linarith only [D.time 0,D.time 1,D.time 2,D.time 3]

theorem probe_strict (D : Tetra) (r j : I4) (ne : j≠r) :
    0<D.form j (sectionMap (normalize (D.panelProbe r))) := by
  rw [at_normalize (D.probe_time r).ne',map_smul]
  change 0< _ * D.form j (combine (weight r) D.ray)
  rw [D.evaluate,weight,if_neg ne,one_mul]
  exact mul_pos (inv_pos.mpr (D.probe_time r)) D.positive

/-- A closed physical simplex containing the three corner points also
contains a single point of the open panel of the source simplex. -/
theorem probe_mem (D E : Tetra) (r : I4)
    (h : ∀ j,j≠r → normalize (D.ray j)∈cut E.ray) :
    normalize (D.panelProbe r)∈cut E.ray := by
  apply (E.halfspaces _).mpr
  intro i
  rw [at_normalize (D.probe_time r).ne',map_smul]
  apply mul_nonneg (inv_nonneg.mpr (D.probe_time r).le)
  change 0≤E.form i (∑ j,weight r j • D.ray j)
  rw [map_sum]
  apply Finset.sum_nonneg
  intro j _
  by_cases e : j=r
  · simp [weight,e]
  · simp only [weight,if_neg e,one_smul]
    have hh := (E.halfspaces _).mp (h j e) i
    rw [at_normalize (D.time j).ne',map_smul] at hh
    exact nonneg_of_mul_nonneg_right hh (inv_pos.mpr (D.time j))

end Tetra

variable {S : Type*} {b : Bool} {V : Table S} {root : S} {ok : Valid b V}
local notation "D" => SquareHex.Lift.Record.placed (registered b V root ok) representation (chambers b V)

/-- Any family of incident labels closed under seams through p exhausts
all labels through p once the physical developing map is injective. -/
private theorem seam_closed {L X : Type*} {domains : L→Set X} {adj : L→L→Prop}
    (sym : Symmetric adj) (inject : Function.Injective (develop domains adj))
    (p : X) (C : L→Prop) (x : L) (hx : p∈domains x) (base : C x)
    (step : ∀ a c,adj a c → C a → p∈domains a → p∈domains c → C c)
    {y : L} (hy : p∈domains y) : C y := by
  let pred (a : Piece domains) := a.2.val=p ∧ C a.1
  have along {a c : Piece domains} (eq : a.2.val=c.2.val) (h : adj a.1 c.1)
      (good : pred a) : pred c := by
    have cp := eq.symm.trans good.1
    exact ⟨cp,step _ _ h good.2 (good.1 ▸ a.2.property) (cp ▸ c.2.property)⟩
  let obs : Space domains adj→Prop := Quot.lift pred (by
    rintro a c ⟨eq,h⟩
    exact propext ⟨along eq h,along eq.symm (sym h)⟩)
  have eq := inject (a₁:=includeAt domains adj x p hx) (a₂:=includeAt domains adj y p hy) rfl
  have good : obs (includeAt domains adj x p hx) := ⟨rfl,base⟩
  exact (eq ▸ good : obs (includeAt domains adj y p hy)).2

private theorem incident_closed (inject : Function.Injective (develop D (registered b V root ok).adj))
    (p : Point) (C : (registered b V root ok).Label→Prop) (x) (hx : p∈D x) (base : C x)
    (step : ∀ z r, C z → p∈D z → p∈D ((registered b V root ok).cross z r) →
      C ((registered b V root ok).cross z r)) {y} (hy : p∈D y) : C y := by
  apply seam_closed (adj:=(registered b V root ok).adj) _ inject p C x hx base _ hy
  · rintro a _ ⟨r,rfl⟩
    exact ⟨r,Subtype.ext ((registered b V root ok).twice a.val r)⟩
  · rintro a _ ⟨r,rfl⟩
    exact step a r

/-- The closed chambers through all three retained material corners are
precisely the flag and its rank-r successor. This holds at every lifted
label of a packet-certified finite record. -/
theorem panel_incidence [Finite S] (packets : ∀ s r,Nonempty (Packet b V s r))
    (x y : (registered b V root ok).Label) (r : I4) :
    (∀ j,j≠r → corner j x∈D y) ↔ y=x ∨ y=(registered b V root ok).cross x r := by
  constructor
  · intro common
    let u := Tetra.normalize ((atLabel x).panelProbe r)
    have own : u∈cut (atLabel x).ray := (atLabel x).probe_mem _ r (fun j _=>(atLabel x).vertex_mem j)
    obtain ⟨p,_,hp⟩ := (atLabel x).flat_body.ge own
    have get {z : (registered b V root ok).Label} (h : ∀ j,j≠r → corner j x∈D z) : p∈D z := by
      apply (domain_label _ _).mpr
      rw [hp]
      apply (atLabel x).probe_mem _ r
      intro j ne; rw [←corner_flat]; exact (domain_label _ _).mp (h j ne)
    have hx : p∈D x := get (fun j _=>corner_inside j x)
    have cx : p∈D ((registered b V root ok).cross x r) := get (fun j ne=>by rw [←corner_stay j x r (Ne.symm ne)]; exact corner_inside _ _)
    apply incident_closed (physical_injective packets) p (fun z=>z=x ∨ z=(registered b V root ok).cross x r) x hx (Or.inl rfl) _ (get common)
    intro z j inPair hz next
    have van := (contact z j).on_plane ((domain_label _ _).mp hz) ((domain_label _ _).mp next)
    rcases inPair with e|e
    · subst z
      by_cases h : j=r
      · exact Or.inr (h ▸ rfl)
      · exact False.elim (((atLabel x).probe_strict r j h).ne' (by simpa only [hp] using van))
    · subst z
      by_cases h : j=r
      · subst j; exact Or.inl (Subtype.ext ((registered b V root ok).twice x.val r))
      · have atX := (contact x r).rim ((domain_label _ _).mp hx) ((domain_label _ _).mp cx) j van
        exact False.elim (((atLabel x).probe_strict r j h).ne' (by simpa only [hp] using atX))
  · rintro (rfl|rfl) j ne
    · exact corner_inside j _
    · rw [←corner_stay j x r (Ne.symm ne)]
      exact corner_inside j _

theorem corners_injective [Finite S] (packets : ∀ s r,Nonempty (Packet b V s r))
    (x y : (registered b V root ok).Label) (h : ∀ j,corner j x=corner j y) : x=y := by
  have contains (j : I4) : corner j x∈D y := h j ▸ corner_inside j y
  obtain e|e := (panel_incidence packets x y 0).mp (fun j _=>contains j)
  · exact e.symm
  · exact False.elim (corner_away 0 x (e ▸ contains 0))

/-- A material point in the open chamber is contained in no other
registered chamber. The point is the projective sum of all four rays. -/
theorem private_point [Finite S] (packets : ∀ s r,Nonempty (Packet b V s r))
    (x : (registered b V root ok).Label) : ∃ p∈D x,∀ y : (registered b V root ok).Label,p∈D y → y=x := by
  let P := atLabel x
  let z := combine (fun _=>1) P.ray
  have tm : 0<z 3 := by
    simp only [z,combine,one_smul,Fin.sum_univ_four,Pi.add_apply]
    linarith only [P.time 0,P.time 1,P.time 2,P.time 3]
  have strict (j : I4) : 0<P.form j (sectionMap (Tetra.normalize z)) := by
    rw [Tetra.at_normalize tm.ne',map_smul]
    change 0< _ * P.form j (combine _ _)
    rw [P.evaluate,one_mul]; exact mul_pos (inv_pos.mpr tm) P.positive
  have inside : Tetra.normalize z∈cut P.ray := (P.halfspaces _).mpr (fun j=>(strict j).le)
  obtain ⟨p,_,hp⟩ := P.flat_body.ge inside
  have px : p∈D x := (domain_label _ _).mpr (hp.symm ▸ inside)
  refine ⟨p,px,fun y h=>incident_closed (physical_injective packets) p (fun a=>a=x) x px rfl ?_ h⟩
  rintro a j rfl ha next
  have van := (contact a j).on_plane ((domain_label _ _).mp ha) ((domain_label _ _).mp next)
  exact False.elim ((strict j).ne' (by simpa only [hp] using van))

end
end SquareHex.MixedMoves.KleinFans
#print axioms SquareHex.MixedMoves.KleinFans.panel_incidence
#print axioms SquareHex.MixedMoves.KleinFans.corners_injective
#print axioms SquareHex.MixedMoves.KleinFans.private_point
