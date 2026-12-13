import FiniteKleinCongruence
import Mathlib.LinearAlgebra.Span.Basic

/-! Recover an ambient hyperbolic isometry from local distance observations
along rank words. The physical frames are ordered quadruples of actual
Klein points. No ambient alignment or group homomorphism is assumed. -/
namespace SquareHex.Flag
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable.Polygon
abbrev Frame := Fin 4 → Point

private noncomputable def probe (p : Point) : R4 →ₗ[ℝ] ℝ where
  toFun v := Projective.form (unitLift p) v
  map_add' v w := by simp [Projective.form, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp [Projective.form, Finset.mul_sum, smul_eq_mul, mul_assoc,mul_comm]

/-- Nondegenerate physical frames determine a point by four distances. -/
theorem frame_separates (f : Frame)
    (spans : Submodule.span ℝ (range (fun i => unitLift (f i))) = ⊤)
    {p q : Point} (same : ∀ i, pairing p (f i) = pairing q (f i)) : p = q := by
  have e : probe p = probe q := by
    apply LinearMap.ext_on_range spans
    intro i
    exact (lift_pair p _).trans ((same i).trans (lift_pair q _).symm)
  apply inject_lift
  funext j
  let v : R4 := fun i => if i = j then 1 else 0
  have eq := DFunLike.congr_fun e v
  change Projective.form (unitLift p) v = Projective.form (unitLift q) v at eq
  simp [Projective.form,v, mul_ite] at eq
  exact eq.resolve_right (by by_cases h : j = 3 <;> simp [weight,h])

structure Data (S C : Type*) where
  frame : S → Frame
  tag : S → C
  next : Fin 4 → S → S

variable {S T C : Type*}
def walk (D : Data S C) (s : S) : List (Fin 4) → S
  | [] => s
  | r :: tail => walk D (D.next r s) tail

def frameMap (g : Motion) (f t : Frame) := ∀ i, g.toEquiv (f i) = t i

/-- Internal Gram and one-step cross-Gram entries are local observations.
The latter prevent a reflection through the shared panel going unseen. -/
def dataAt (D : Data S C) (B : Data T C) (s : S) (t : T) :=
  D.tag s = B.tag t ∧
  (∀ i j, pairing (D.frame s i) (D.frame s j) = pairing (B.frame t i) (B.frame t j)) ∧
  ∀ r i j, pairing (D.frame (D.next r s) i) (D.frame s j) =
    pairing (B.frame (B.next r t) i) (B.frame t j)

def language (D : Data S C) (B : Data T C) (s : S) (t : T) :=
  ∀ w, dataAt D B (walk D s w) (walk B t w)

def packet (g : Motion) (D : Data S C) (B : Data T C) (s : S) (t : T) :=
  D.tag s = B.tag t ∧ frameMap g (D.frame s) (B.frame t) ∧
  ∀ r, frameMap g (D.frame (D.next r s)) (B.frame (B.next r t))

/-- Extensional congruence of the two complete placed marked flag
families, including all four physical neighbors and the specified root. -/
def carries (g : Motion) (D : Data S C) (B : Data T C) (s : S) (t : T) :=
  frameMap g (D.frame s) (B.frame t) ∧
  (∀ u, ∃ v, packet g D B u v) ∧ ∀ v, ∃ u, packet g D B u v

private theorem across {D : Data S C} {B : Data T C} {s t} {g : Motion}
    (spans : Submodule.span ℝ (range (fun i => unitLift (B.frame t i))) = ⊤)
    (atRoot : dataAt D B s t) (align : frameMap g (D.frame s) (B.frame t)) (r : Fin 4) :
    frameMap g (D.frame (D.next r s)) (B.frame (B.next r t)) := by
  intro i
  apply frame_separates _ spans
  intro j
  calc _ = pairing (D.frame (D.next r s) i) (D.frame s j) := by rw [← align j,pairing_motion]
       _ = _ := atRoot.2.2 r i j

private theorem along {D : Data S C} {B : Data T C} {s t} {g : Motion}
    (spans : ∀ v, Submodule.span ℝ (range (fun i => unitLift (B.frame v i))) = ⊤)
    (h : language D B s t) (align : frameMap g (D.frame s) (B.frame t)) (w : List (Fin 4)) :
    frameMap g (D.frame (walk D s w)) (B.frame (walk B t w)) := by
  induction w generalizing s t with
  | nil => exact align
  | cons r tail ih => exact ih (fun v => h (r::v)) (across (spans t) (h []) align r)

private theorem match_packet {D : Data S C} {B : Data T C} {s t} {g : Motion}
    (h : packet g D B s t) : dataAt D B s t := by
  refine ⟨h.1,fun i j => ?_, fun r i j => ?_⟩
  · rw [← h.2.1 i, ← h.2.1 j, pairing_motion]
  · rw [← h.2.2 r i, ← h.2.1 j, pairing_motion]

private theorem from_packets {D : Data S C} {B : Data T C} {g : Motion}
    (faithful : Function.Injective B.frame) (map : ∀ u, ∃ v, packet g D B u v)
    {s t} (align : frameMap g (D.frame s) (B.frame t)) : language D B s t := by
  intro w
  induction w generalizing s t with
  | nil =>
    obtain ⟨v,p⟩ := map s
    have e : v = t := faithful (funext fun i => (p.2.1 i).symm.trans (align i))
    exact e ▸ match_packet p
  | cons r w ih =>
    obtain ⟨v,p⟩ := map s
    have e : v = t := faithful (funext fun i => (p.2.1 i).symm.trans (align i))
    subst v
    exact ih (p.2.2 r)

/-- For two connected placed flag systems, agreement after all words is
equivalent to a unique actual Klein isometry carrying all marked flags
and their rank-neighbors, with the given root alignment. -/
theorem based_congruence (D : Data S C) (B : Data T C) (s : S) (t : T)
    (reachableD : ∀ u, ∃ w, walk D s w = u) (reachableB : ∀ v, ∃ w, walk B t w = v)
    (faithful : Function.Injective B.frame)
    (spans : ∀ v, Submodule.span ℝ (range (fun i => unitLift (B.frame v i))) = ⊤) :
    language D B s t ↔ ∃! g : Motion, carries g D B s t := by
  constructor
  · intro h
    obtain ⟨g,root⟩ := finite_congruence (D.frame s) (B.frame t) (h []).2.1
    have packets (w : List (Fin 4)) : packet g D B (walk D s w) (walk B t w) :=
      ⟨(h w).1,along spans h root w,across (spans _) (h w) (along spans h root w)⟩
    refine ⟨g,⟨root,?_,?_⟩,?_⟩
    · intro u; obtain ⟨w,rfl⟩ := reachableD u; exact ⟨_,packets w⟩
    · intro v; obtain ⟨w,rfl⟩ := reachableB v; exact ⟨_,packets w⟩
    · intro m hm
      have eq (p : Point) : m.toEquiv p = g.toEquiv p := by
        apply frame_separates _ (spans t)
        intro i
        calc pairing (m.toEquiv p) (B.frame t i) = pairing p (D.frame s i) := by
               rw [← hm.1 i,pairing_motion]
             _ = pairing (g.toEquiv p) (B.frame t i) := by rw [← root i,pairing_motion]
      cases m; cases g
      congr 1
      exact Equiv.ext eq
  · rintro ⟨g,hg,_⟩
    exact from_packets faithful hg.2.1 hg.1

abbrev Signature (C : Type*) := C × (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ)
noncomputable def signature (D : Data S C) (s : S) : Signature C :=
  (D.tag s, fun i j => pairing (D.frame s i) (D.frame s j),
    fun r i j => pairing (D.frame (D.next r s) i) (D.frame s j))

private theorem signature_eq (D : Data S C) (B : Data T C) (s : S) (t : T) :
    signature D s = signature B t ↔ dataAt D B s t := by
  simp only [signature, Prod.mk.injEq, funext_iff, dataAt]

/-- A finite presentation records one signature and four successors per
state. Presenting a physical flag system is a local equality at each
flag and rank; injectivity of the map to the finite states is unnecessary. -/
structure Table (Q C : Type*) where
  obs : Q → Signature C
  step : Fin 4 → Q → Q

def presents {Q : Type*} (D : Data S C) (H : Table Q C) (state : S → Q) :=
  (∀ s, H.obs (state s) = signature D s) ∧
    ∀ s r, H.step r (state s) = state (D.next r s)

def checks {Q R : Type*} (H : Table Q C) (J : Table R C) (q : Q) (r : R)
    (pairs : Finset (Q × R)) :=
  (q,r) ∈ pairs ∧ ∀ z ∈ pairs, H.obs z.1 = J.obs z.2 ∧
    ∀ k, (H.step k z.1, J.step k z.2) ∈ pairs

private theorem walk_snoc (D : Data S C) (s : S) (w : List (Fin 4)) (r : Fin 4) :
    walk D s (w ++ [r]) = D.next r (walk D s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Congruence along all ranked words, including their labels. Word-indexed
alignment makes sense before global injectivity or faithfulness of the
unfolded chambers is known. -/
def word_alignment (g : Motion) (D : Data S C) (B : Data T C) (s : S) (t : T) :=
  ∀ w, D.tag (walk D s w)=B.tag (walk B t w) ∧
    frameMap g (D.frame (walk D s w)) (B.frame (walk B t w))

theorem word_congruence (D : Data S C) (B : Data T C) (s : S) (t : T)
    (spans : ∀ v, Submodule.span ℝ (range (fun i=>unitLift (B.frame v i)))=⊤) :
    language D B s t ↔ ∃! g : Motion, word_alignment g D B s t := by
  constructor
  · intro h
    obtain ⟨g,atRoot⟩ := finite_congruence (D.frame s) (B.frame t) (h []).2.1
    refine ⟨g,fun w => ⟨(h w).1,along spans h atRoot w⟩,?_⟩
    intro m aligns
    have eq (p : Point) : m.toEquiv p=g.toEquiv p := by
      apply frame_separates _ (spans t)
      intro i
      have root : m.toEquiv (D.frame s i)=B.frame t i := (aligns []).2 i
      calc _ = pairing p (D.frame s i) := by rw [←root,pairing_motion]
           _ = _ := by rw [←atRoot i,pairing_motion]
    cases m; cases g; congr 1
    exact Equiv.ext eq
  · rintro ⟨g,aligned,_⟩ w
    apply match_packet (g:=g)
    refine ⟨(aligned w).1,(aligned w).2,?_⟩
    intro r
    simpa only [walk_snoc] using (aligned (w++[r])).2

theorem language_iff_certificate {Q R : Type*} [Fintype Q] [Fintype R]
    (D : Data S C) (B : Data T C) (H : Table Q C) (J : Table R C)
    (state : S → Q) (other : T → R) (pd : presents D H state) (pb : presents B J other)
    (s : S) (t : T) :
    language D B s t ↔ ∃ pairs, checks H J (state s) (other t) pairs := by
  classical
  constructor
  · intro h
    let seen := fun p : Q × R => ∃ w, (state (walk D s w), other (walk B t w)) = p
    let pairs := Finset.univ.filter seen
    have mem (p : Q × R) : p ∈ pairs ↔ seen p := by simp [pairs]
    refine ⟨pairs,(mem _).mpr ⟨[],rfl⟩,?_⟩
    intro p hp
    obtain ⟨w,rfl⟩ := (mem p).mp hp
    refine ⟨(pd.1 _).trans (((signature_eq _ _ _ _).mpr (h w)).trans (pb.1 _).symm), ?_⟩
    intro r
    apply (mem _).mpr
    exact ⟨w ++ [r],by simp [walk_snoc,pd.2,pb.2]⟩
  · rintro ⟨pairs,root,closed⟩ w
    have prove (x : S) (y : T) (xy : (state x,other y) ∈ pairs) (v : List (Fin 4)) :
        (state (walk D x v),other (walk B y v)) ∈ pairs := by
      induction v generalizing x y with
      | nil => exact xy
      | cons i _ ih =>
        apply ih
        simpa [pd.2,pb.2] using (closed _ xy).2 i
    apply (signature_eq _ _ _ _).mp
    exact (pd.1 _).symm.trans (((closed _ (prove s t root w)).1).trans (pb.1 _))

/-- A finite closed relation of paired states exists exactly when a
unique ambient motion aligns the based placed systems. It suffices to
supply both observation tables and verify their local physical meanings. -/
theorem finite_ambient_iff {Q R : Type*} [Fintype Q] [Fintype R]
    (D : Data S C) (B : Data T C) (H : Table Q C) (J : Table R C)
    (state : S → Q) (other : T → R) (pd : presents D H state) (pb : presents B J other)
    (s : S) (t : T) (reachableD : ∀ u, ∃ w, walk D s w = u)
    (reachableB : ∀ v, ∃ w, walk B t w = v)
    (faithful : Function.Injective B.frame)
    (spans : ∀ v, Submodule.span ℝ (range (fun i => unitLift (B.frame v i))) = ⊤) :
    (∃ pairs, checks H J (state s) (other t) pairs) ↔ ∃! g : Motion, carries g D B s t :=
  (language_iff_certificate D B H J state other pd pb s t).symm.trans
    (based_congruence D B s t reachableD reachableB faithful spans)

/-- A symmetry of flags is an actual bijection on both label sets, with all
rank successors, observations and the chosen root respected. -/
def transports (g : Motion) (D : Data S C) (B : Data T C) (root : S) (other : T)
    (e : S ≃ T) := e root = other ∧ ∀ u, D.tag u = B.tag (e u) ∧
      frameMap g (D.frame u) (B.frame (e u)) ∧
      ∀ k, e (D.next k u) = B.next k (e u)

/-- Extensional correspondence upgrades to a genuine flag permutation
when frames identify the source flags as well as target flags. -/
theorem carries_iff_equiv (D : Data S C) (B : Data T C) (s : S) (t : T) (g : Motion)
    (fd : Function.Injective D.frame) (fb : Function.Injective B.frame) :
    carries g D B s t ↔ ∃! e : S ≃ T, transports g D B s t e := by
  classical
  constructor
  · intro h
    choose f hf using h.2.1
    have identifies {u : S} {v : T} (p : frameMap g (D.frame u) (B.frame v)) : f u = v :=
      fb (funext fun i => ((hf u).2.1 i).symm.trans (p i))
    have inj : Function.Injective f := by
      intro u v same
      apply fd
      funext i
      apply g.toEquiv.injective
      rw [(hf u).2.1 i,(hf v).2.1 i,same]
    have surj : Function.Surjective f := by
      intro v
      obtain ⟨u,p⟩ := h.2.2 v
      exact ⟨u,identifies p.2.1⟩
    let e := Equiv.ofBijective f ⟨inj,surj⟩
    refine ⟨e,⟨identifies h.1,fun u => ⟨(hf u).1,(hf u).2.1,
      fun k => identifies ((hf u).2.2 k)⟩⟩,?_⟩
    intro e' he'
    exact Equiv.ext (fun u => (identifies ((he'.2 u).2.1)).symm)
  · rintro ⟨e,⟨root,h⟩,_⟩
    have p (u : S) : packet g D B u (e u) := by
      refine ⟨(h u).1,(h u).2.1,fun k => ?_⟩
      rw [←(h u).2.2 k]
      exact (h _).2.1
    exact ⟨root ▸ (h s).2.1,fun u => ⟨e u,p u⟩,fun v => ⟨e.symm v,by simpa using p (e.symm v)⟩⟩

/-- The checked finite relation classifies based ambient motions and their
induced rank-preserving bijections on actual flags when both flag families
are faithful. The two uniqueness assertions concern ambient maps and
permutations separately. -/
theorem finite_marked_ambient_iff {Q R : Type*} [Fintype Q] [Fintype R]
    (D : Data S C) (B : Data T C) (H : Table Q C) (J : Table R C)
    (state : S → Q) (other : T → R) (pd : presents D H state) (pb : presents B J other)
    (s : S) (t : T) (reachableD : ∀ u, ∃ w, walk D s w = u)
    (reachableB : ∀ v, ∃ w, walk B t w = v)
    (fd : Function.Injective D.frame) (fb : Function.Injective B.frame)
    (spans : ∀ v, Submodule.span ℝ (range (fun i => unitLift (B.frame v i))) = ⊤) :
    (∃ pairs, checks H J (state s) (other t) pairs) ↔
      ∃! g : Motion, ∃! e : S ≃ T, transports g D B s t e := by
  rw [finite_ambient_iff D B H J state other pd pb s t reachableD reachableB fb spans]
  exact existsUnique_congr (fun g => carries_iff_equiv D B s t g fd fb)

end SquareHex.Flag
#print axioms SquareHex.Flag.frame_separates
#print axioms SquareHex.Flag.based_congruence
#print axioms SquareHex.Flag.finite_ambient_iff

/-- info: 'SquareHex.Flag.carries_iff_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.Flag.carries_iff_equiv

/-- info: 'SquareHex.Flag.finite_marked_ambient_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.Flag.finite_marked_ambient_iff

/-- info: 'SquareHex.Flag.word_congruence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.Flag.word_congruence
