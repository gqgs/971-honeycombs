import LinkInventory

/-! Explicit alternate input for the incidence-free Klein tilings. The faces
of each supplied cone fan are the actual tagged cells meeting the actual site.
Its spherical fan is allowed any number of rays. -/
namespace FreeInventory
open Census.Geometry
noncomputable section

private instance : Fintype Kind := Fintype.ofList [.tetra,.truncatedTetra,.truncatedOcta]
  (fun k => by cases k <;> decide)

abbrev AtSite (X : Family) (x : Point) := (k : Kind) × corners X x k
def cornerFintype {X : Family} (h : Palette X) (x : Point) : Fintype (AtSite X x) := by
  letI (k : Kind) : Fintype (corners X x k) := (corners_finite X h x k).fintype
  exact inferInstanceAs (Fintype ((k : Kind) × corners X x k))

def CornerFanAt (X : Family) (h : Palette X) (x : Point) : Prop :=
  letI := cornerFintype h x
  ∃ (n : Nat) (A : Cone.Fan (AtSite X x) (Fin n) (ℝ × ℝ × ℝ)) (L : LinkData A),
    ∀ f, L.kind f=f.1

theorem area_of_corner_fan (X : Family) (h : Palette X) (x : Point) (cert : CornerFanAt X h x) :
    AreaBudget X x := by
  letI (k : Kind) : Fintype (corners X x k) := (corners_finite X h x k).fintype
  letI : Fintype (AtSite X x) := cornerFintype h x
  obtain ⟨n,A,L,owners⟩ := cert
  have tally (k : Kind) : kindCount L.kind k = count X x k := by
    unfold kindCount count
    simp_rw [owners]
    rw [Fintype.sum_sigma]
    simp [Nat.card_eq_fintype_card]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ ne; simp [ne]
    · simp
  have numerals := L.inventory
  rw [tally,tally,tally] at numerals
  exact (area_iff _ _ _).mpr numerals

def PhysicalCornerFans : Prop := ∀ X, ∀ h : Palette X, ∀ x, site X x → CornerFanAt X h x

theorem classes_of_corner_fans (cert : PhysicalCornerFans) :
    Nonempty (Quotient full ≃ Quotient ambient) ∧ Nonempty (Quotient proper ≃ Quotient oriented) :=
  classes_of_area_law fun X h x hx => area_of_corner_fan X h x (cert X h x hx)

theorem census_of_corner_fans (fans : PhysicalCornerFans)
    (released : Nonempty (Quotient ambient ≃ Fin 10242) ∧ Nonempty (Quotient oriented ≃ Fin 10612)) :
    Nonempty (Quotient full ≃ Fin 10242) ∧ Nonempty (Quotient proper ≃ Fin 10612) := by
  obtain ⟨⟨a⟩,⟨b⟩⟩ := classes_of_corner_fans fans
  exact ⟨⟨a.trans released.1.some⟩,⟨b.trans released.2.some⟩⟩

#print axioms census_of_corner_fans
#print axioms area_of_corner_fan
#print axioms classes_of_corner_fans
end
end FreeInventory
