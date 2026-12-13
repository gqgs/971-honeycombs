import NativeJunctionRoots

/-! Exactly which signed displacement sums are the physical nearest sites
at an interior native junction, with a converse for every regular direction. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section SquareHex.Sweep
noncomputable section
variable {I : Type*} [Finite I] (C : CellData I)
local instance : Fintype (Walls C) := Fintype.ofFinite _

def live (p : Point) := Finset.univ.filter (fun w : Walls C => wallForm C w (flat p)=0)
def shellOrigin (a p : Point) := liftOrigin C a+
  ∑ w∈Finset.univ.filter (fun w : Walls C => wallForm C w (flat p)≠0),
    pol (wallForm C w (flat p)) • halfNormal C w
def signTerm (Y d : R4) := pol (-lor Y d) • ((1/2 : ℝ) • d)
def regularProbe (p : Point) (Y : R4) := ∀ w∈live C p, lor Y (normal C w)≠0
def shellSum (a p : Point) (Y : R4) :=
  shellOrigin C a p+∑ w∈live C p, signTerm Y (normal C w)

theorem live_iff (p : Point) (w : Walls C) : w∈live C p ↔ probe C w p=0 := by
  simp [live,wall_measure,(radius_pos p).ne']
private theorem wall_derivative {p : Point} {w : Walls C} (hit : w∈live C p) (Y : R4) :
    (wallForm C w).linear (tangent Y (flat p))= -lor Y (normal C w) := by
  have h : -raw (normal C w) (flat p)=0 := (Finset.mem_filter.mp hit).2
  have v := tangent_raw (normal C w) Y (flat p)
  rw [neg_eq_zero.mp h,mul_zero,sub_zero] at v
  change -((raw (normal C w)).linear (tangent Y (flat p)))=_
  rw [v]

private theorem germ_sum (a p : Point) (Y : R4) :
    chamberSite C a (germ (wallForm C) (flat p) (tangent Y (flat p)))=shellSum C a p Y := by
  classical
  let f := wallForm C
  let s := germ f (flat p) (tangent Y (flat p))
  let term := fun w => (if s w then (1:ℝ) else -1) • halfNormal C w
  have act (w) (h : w∈live C p) : term w=signTerm Y (normal C w) := by
    have e := (Finset.mem_filter.mp h).2
    simp [term,s,germ,f,e,pol,signTerm,halfNormal,wall_derivative C h]
  have off (w) (h : w∈Finset.univ.filter (fun w : Walls C => f w (flat p)≠0)) :
      term w=pol (f w (flat p)) • halfNormal C w := by
    simp [term,s,germ,(Finset.mem_filter.mp h).2,pol]
  change liftOrigin C a+∑ w,term w=_
  rw [←Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => f w (flat p)=0) term]
  change liftOrigin C a+((∑ w∈live C p,term w)+_)=_
  rw [Finset.sum_congr rfl act,Finset.sum_congr rfl off]
  unfold shellSum shellOrigin; dsimp only [f]; abel

/-- These are the *actual* unit lifts of all nearest sites, in both
directions. The Lorentz probe ranges over four-vectors and only its
values on the tangent mirrors enter the finite sum. -/
theorem shell_lifts {a p : Point} (base : Vertex C a) (inside : flat p∈interior (nativeBody C)) :
    unitLift '' nearestSet (physicalSites C a) p =
      shellSum C a p '' {Y | regularProbe C p Y} := by
  classical
  let f := wallForm C
  let germAt (Y : R4) := germ f (flat p) (tangent Y (flat p))
  have weak {s} (hs : (chamber C s).Nonempty) :
      flat p∈closure (chamber C s) ↔ ∀ w, 0≤SquareHex.Zone.oriented (s w) (f w) (flat p) := by
    change flat p∈closure (SquareHex.Zone.positive (nativeBody C) _) ↔ _
    rw [SquareHex.Zone.chamber_closure (P:=nativeBody C) C.compact.isClosed (nativeConvex C) _ hs]
    exact ⟨fun h => h.2,fun h => ⟨interior_subset inside,h⟩⟩
  ext v; constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨s,hs,eq⟩ := hq.1
    have strict := (native_site_in_chamber C base hs eq).2
    have inc := (weak hs).mp ((metric_incident C base (interior_subset inside) hs eq).2 hq)
    have valueQ (w) : f w (flat q)=(-lor (unitLift q) (normal C w))*radius q := by
      change wallForm C w (flat q)=_
      rw [wall_measure,lor_comm (unitLift q),neg_mul]; rfl
    have off (w) : lor (unitLift q) (normal C w)≠0 := by
      intro bad; have h := strict w
      change 0<SquareHex.Zone.oriented (s w) (f w) (flat q) at h
      cases e : s w <;> simp [SquareHex.Zone.oriented,e,valueQ,bad] at h
    have same : germAt (unitLift q)=s := by
      funext w
      by_cases hit : f w (flat p)=0
      · have mem : w∈live C p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
        have h := strict w; change 0<SquareHex.Zone.oriented (s w) (f w) (flat q) at h
        change decide (0 < (if f w (flat p)=0 then (wallForm C w).linear _ else f w (flat p))) = _
        rw [if_pos hit,wall_derivative C mem]
        cases e : s w <;> simp [SquareHex.Zone.oriented,e,valueQ] at h ⊢
        · exact (nonneg_of_mul_nonneg_left h.le (radius_pos q))
        · exact neg_of_mul_neg_left h (radius_pos q).le
      · have h := inc w
        cases e : s w <;> simp [germAt,germ,hit,SquareHex.Zone.oriented,e] at h ⊢
        · exact h
        · exact lt_of_le_of_ne h (Ne.symm hit)
    exact ⟨unitLift q,fun w _ => off w,(germ_sum C a p _).symm.trans ((congrArg (chamberSite C a) same).trans eq)⟩
  · rintro ⟨Y,reg,rfl⟩
    have rg : regularAt f (flat p) (tangent Y (flat p)) := by
      intro w h
      have m : w∈live C p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      change (wallForm C w).linear _ ≠ 0
      rw [wall_derivative C m]; exact neg_ne_zero.mpr (reg w m)
    obtain ⟨t,_,mem,g⟩ := onRay f inside (tangent Y (flat p)) rg
    have ok : (chamber C (germAt Y)).Nonempty := ⟨_,interior_subset mem,g⟩
    have close : flat p∈closure (chamber C (germAt Y)) := (weak ok).mpr (fun w => by
      by_cases h : f w (flat p)=0
      · cases germAt Y w <;> simp [SquareHex.Zone.oriented,h]
      · rcases lt_or_gt_of_ne h with n|pos
        · simp [germAt,germ,h,SquareHex.Zone.oriented,n.not_gt,n.le]
        · simp [germAt,germ,h,SquareHex.Zone.oriented,pos,pos.le])
    obtain ⟨q,eq⟩ := native_future_unit C base ok
    exact ⟨q,(metric_incident C base (interior_subset inside) ok eq).1 close,eq.symm.trans (germ_sum C a p Y)⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.shell_lifts
