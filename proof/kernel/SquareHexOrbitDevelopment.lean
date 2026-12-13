import SquareHexGlobalDevelopment

/-! Group-labelled placements with an explicit finite set of side moves.
Stabilizer generators can also be side moves, identifying coincident framed
chambers. No prior discreteness or faithfulness of the group is required. -/
namespace SquareHex.Orbit
open Set Topology Census.Geometry Census.PieceGluing SquareHex.Development
noncomputable section
variable {G : Type*} [Group G]

structure Representation (G : Type*) [Group G] where
  motion : G → Motion
  identity : ∀ x, (motion 1).toEquiv x=x
  product : ∀ g h x, (motion (g*h)).toEquiv x=(motion g).toEquiv ((motion h).toEquiv x)

def domain (R : Representation G) (Q : Set Point) (g : G) : Set Point := (R.motion g).toEquiv '' Q
def adjacent (s : Finset G) (g h : G) := ∃ a ∈ s, h=g*a

private theorem root_domain (R : Representation G) (Q : Set Point) : domain R Q 1 = Q := by
  ext x; constructor
  · rintro ⟨y,hy,rfl⟩; rwa [R.identity]
  · exact fun h => ⟨x,h,R.identity x⟩

private theorem moved (R : Representation G) (Q : Set Point) (g h : G) (x : Point) :
    x∈domain R Q h ↔ (R.motion g).toEquiv x ∈ domain R Q (g*h) := by
  constructor
  · rintro ⟨y,hy,rfl⟩; exact ⟨y,hy,R.product g h y⟩
  · rintro ⟨y,hy,eq⟩; exact ⟨y,hy,(R.motion g).toEquiv.injective ((R.product g h y).symm.trans eq)⟩

private def relabel (R : Representation G) (Q : Set Point) (s : Finset G) (g : G) :
    Relabel (domain R Q) (adjacent s) where
  labels := Equiv.mulLeft g
  motion := R.motion g
  dom := moved R Q g
  seam i j := by
    constructor
    · rintro ⟨a,ha,rfl⟩; exact ⟨a,ha,(mul_assoc _ _ _).symm⟩
    · rintro ⟨a,ha,eq⟩; exact ⟨a,ha,mul_left_cancel (eq.trans (mul_assoc g i a))⟩

private theorem finite_adj (s : Finset G) : finiteNeighbors (adjacent s) := by
  intro j
  apply ((s.finite_toSet.image (fun a => j*a)).union (s.finite_toSet.image (fun a => j*a⁻¹))).subset
  rintro k (⟨t,ht,rfl⟩|⟨t,ht,h⟩)
  · exact Or.inl ⟨t,ht,rfl⟩
  · exact Or.inr ⟨t,ht,by rw [h]; simp⟩

private theorem connected_labels (R : Representation G) (Q : Set Point) (s : Finset G)
    (generate : ∀ g : G, ∃ w : List G, (∀ t ∈ w, t ∈ s) ∧ w.prod=g)
    (seams : ∀ a ∈ s, (Q ∩ domain R Q a).Nonempty) : ∀ i j,
    Relation.ReflTransGen (fun i j => adjacent s i j ∧ (domain R Q i ∩ domain R Q j).Nonempty) i j := by
  have path (w : List G) (ok : ∀ t ∈ w, t ∈ s) (i : G) :
      Relation.ReflTransGen (fun i j => adjacent s i j ∧ (domain R Q i ∩ domain R Q j).Nonempty) i (i*w.prod) := by
    induction w generalizing i with
    | nil => simpa using (Relation.ReflTransGen.refl (a:=i) (r:=fun i j => adjacent s i j ∧ (domain R Q i ∩ domain R Q j).Nonempty))
    | cons a w ih =>
      have aok := ok a (List.mem_cons_self ..)
      obtain ⟨y,hy,hya⟩ := seams a aok
      have step : adjacent s i (i*a) ∧ (domain R Q i ∩ domain R Q (i*a)).Nonempty :=
        ⟨⟨a,aok,rfl⟩,_,⟨y,hy,rfl⟩,(moved R Q i a y).mp hya⟩
      simpa [mul_assoc] using (Relation.ReflTransGen.single (r:=fun i j => adjacent s i j ∧ (domain R Q i ∩ domain R Q j).Nonempty) step).trans
        (ih (fun t ht => ok t (List.mem_cons_of_mem _ ht)) (i*a))
  intro i j
  obtain ⟨w,ok,h⟩ := generate (i⁻¹*j)
  simpa [h] using path w ok i

private def motionHomeo (g : Motion) : Point ≃ₜ Point :=
  ⟨g.toEquiv,g.continuous,g.inv.continuous⟩

/-- A finite star at one chamber label transports to the relabelled
chamber; the local data are checked on the compact root chamber alone. -/
def move_star {I : Type*} (D : I → Set Point) (adj : I → I → Prop) (r : Relabel D adj)
    {i x} (S : Star D adj i x) : Star D adj (r.labels i) (r.motion.toEquiv x) := by
  classical
  let k := motionHomeo r.motion
  refine {
    labels := S.labels.map r.labels.toEmbedding
    root := Finset.mem_map.mpr ⟨i,S.root,rfl⟩
    incident := ?_
    complete := ?_
    window := k '' S.window
    openWindow := k.isOpenMap _ S.openWindow
    center := ⟨x,S.center,rfl⟩
    covers := ?_
    galleries := ?_ }
  · intro j hj; obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
    exact (r.dom _ _).mp (S.incident b hb)
  · intro j hj z e hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨t,rfl⟩ := r.labels.surjective z
    apply Finset.mem_map.mpr
    exact ⟨t,S.complete b hb t (e.imp (r.seam _ _).mpr (r.seam _ _).mpr) ((r.dom _ _).mpr hz),rfl⟩
  · rintro y ⟨p,hp,rfl⟩; obtain ⟨b,hb,h⟩ := S.covers p hp
    exact ⟨r.labels b,Finset.mem_map.mpr ⟨b,hb,rfl⟩,(r.dom _ _).mp h⟩
  · rintro y ⟨p,hp,rfl⟩ j hj b hb h1 h2
    obtain ⟨j,hj0,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨b,hb0,rfl⟩ := Finset.mem_map.mp hb
    exact (S.galleries p hp j hj0 b hb0 ((r.dom _ _).mpr h1) ((r.dom _ _).mpr h2)).map r.labels
      (fun t => (r.dom t p).mp) (fun j b => (r.seam j b).mp)

/-- For actual placements by the specified motions, finite generator and
root-residue checks give a homeomorphism of the developed space to H³. -/
def develop_orbit (R : Representation G) (Q : Set Point) (compact : IsCompact Q) (conn : IsPreconnected Q)
    (root : Q) (s : Finset G) (generate : ∀ g : G, ∃ w : List G, (∀ t ∈ w, t ∈ s) ∧ w.prod=g)
    (seams : ∀ a ∈ s, (Q ∩ domain R Q a).Nonempty)
    (stars : ∀ p ∈ Q, Nonempty (Star (domain R Q) (adjacent s) 1 p)) :
    Space (domain R Q) (adjacent s) ≃ₜ Point := by
  apply global_development (domain R Q) (adjacent s) 1 ⟨root.val,(root_domain R Q).symm ▸ root.property⟩
    ((root_domain R Q).symm ▸ compact)
    (fun g => (compact.image (R.motion g).continuous).isClosed)
    (fun g => conn.image _ (R.motion g).continuous.continuousOn)
    (finite_adj s) _ (connected_labels R Q s generate seams)
    (fun g => ⟨relabel R Q s g,mul_one _⟩)
  intro g y hy
  obtain ⟨p,hp,rfl⟩ := hy
  obtain ⟨S⟩ := stars p hp
  have T := move_star (domain R Q) (adjacent s) (relabel R Q s g) S
  change Star _ _ (g*1) ((R.motion g).toEquiv p) at T
  rw [mul_one] at T
  exact ⟨T⟩

@[simp] theorem orbit_coordinate (R : Representation G) (Q : Set Point) (compact : IsCompact Q) (conn : IsPreconnected Q)
    (root : Q) (s : Finset G) (generate : ∀ g : G, ∃ w : List G, (∀ t ∈ w, t ∈ s) ∧ w.prod=g)
    (seams : ∀ a ∈ s, (Q ∩ domain R Q a).Nonempty)
    (stars : ∀ p ∈ Q, Nonempty (Star (domain R Q) (adjacent s) 1 p)) (z : Space (domain R Q) (adjacent s)) :
    develop_orbit R Q compact conn root s generate seams stars z = develop (domain R Q) (adjacent s) z := rfl

/-- The seam of two adjacent labels is exactly the translated root seam.
This checks the interpretation of a supplied whole-facet or stabilizer match. -/
theorem seam_at (R : Representation G) (Q F : Set Point) (g a : G)
    (base : Q ∩ domain R Q a = F) :
    domain R Q g ∩ domain R Q (g*a) = (R.motion g).toEquiv '' F := by
  ext y; obtain ⟨x,rfl⟩ := (R.motion g).toEquiv.surjective y
  rw [←base]
  constructor
  · rintro ⟨⟨z,hz,e⟩,h⟩
    exact ⟨x,⟨(R.motion g).toEquiv.injective e ▸ hz,(moved R Q g a x).mpr h⟩,rfl⟩
  · rintro ⟨z,⟨hz,h⟩,e⟩
    have same : z=x := (R.motion g).toEquiv.injective e
    subst z
    exact ⟨⟨x,hz,rfl⟩,(moved R Q g a x).mp h⟩

end
end SquareHex.Orbit
#print axioms SquareHex.Orbit.move_star
#print axioms SquareHex.Orbit.develop_orbit
#print axioms SquareHex.Orbit.orbit_coordinate
#print axioms SquareHex.Orbit.seam_at
