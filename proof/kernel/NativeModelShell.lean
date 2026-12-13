import NativeShellOrbit

/-! Identify each actual, unoriented native wall with one positive
root of its physical junction frame and reindex the shell sum. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section SquareHex.Sweep
open SquareHex.RootCodes
noncomputable section
variable {I : Type*} [Finite I] (C : CellData I)
local instance : Fintype (Walls C) := Fintype.ofFinite _

def posSet (k : Shape) := (positives k).toFinset
def modelRegular (k : Shape) (r : Fin 3 → R4) (Y : R4) := ∀ z∈posSet k, lor Y (put r z)≠0
def modelSum (k : Shape) (r : Fin 3 → R4) (Y : R4) := ∑ z∈posSet k, signTerm Y (put r z)

private theorem cast_inj : Function.Injective cast3 := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
  obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  exact Prod.ext (by exact_mod_cast h₁) (Prod.ext (by exact_mod_cast h₂) (by exact_mod_cast h₃))
private theorem mat_inj (k : Shape) : Function.Injective (mat (RootCodes.gram k)) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
  obtain ⟨p,q,t⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  cases k <;> norm_num [RootCodes.gram] at p q t <;>
    exact Prod.ext (show a=x by omega) (Prod.ext (show b=y by omega) (show c=z by omega))
omit [Finite I] in
theorem put_inj {r : Fin 3 → R4} {p : Point} (rs : ∀ i, r i∈rootsAt C p) {k : Shape}
    (hg : dataGram C r=cast3 (RootCodes.gram k)) : Function.Injective (put r) := by
  intro v w hit
  have h := congrArg (readings C r) hit
  simp only [readings_put C rs hg] at h
  exact mat_inj k (cast_inj h)
theorem put_negate (r : Fin 3 → R4) (z : RootCodes.Z3) : put r (-z)= -put r z := by
  simp [put,neg_smul]; abel
private theorem positive_height {k : Shape} {z : RootCodes.Z3} (h : z∈posSet k) :
    0<z.1+z.2.1+z.2.2 := by
  cases k <;> simp [posSet,positives,RootCodes.basis] at h
  · rcases h with rfl|rfl|rfl <;> decide
  · rcases h with rfl|rfl|rfl|rfl <;> decide
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
omit [Finite I] in
theorem walls_unique {w u : Walls C} (h : aligned (normal C w) (normal C u)) : w=u := by
  have keying (j : Walls C) : {normal C j,-normal C j}=j.val :=
    j.property.choose_spec.choose_spec.2
  apply Subtype.ext
  rw [←keying w,←keying u]
  rcases h with e|e
  · rw [e]
  · rw [e,neg_neg]; ext v; simp [or_comm]

private theorem aligned_off {Y x y : R4} (h : aligned x y) :
    lor Y x≠0 ↔ lor Y y≠0 := by rcases h with rfl|rfl <;> simp
private theorem aligned_term {Y x y : R4} (h : aligned x y) (hy : lor Y y≠0) :
    signTerm Y x=signTerm Y y := by
  rcases h with rfl|rfl
  · rfl
  · simp only [signTerm,map_neg,neg_neg,pol_neg hy,smul_neg,neg_smul,neg_neg]

/-- A one-to-one correspondence of unoriented mirror keys. Orientations
of the native edge representatives are arbitrary. -/
private theorem reindex_model {p : Point} (inside : flat p∈nativeBody C) {r : Fin 3 → R4}
    (rs : ∀ i, r i∈rootsAt C p) {k : Shape} (hg : dataGram C r=cast3 (RootCodes.gram k)) :
    (∀ Y, regularProbe C p Y ↔ modelRegular k r Y) ∧
    ∀ Y, regularProbe C p Y → modelSum k r Y=∑ w∈live C p, signTerm Y (normal C w) := by
  classical
  have exactR := roots_exact C inside rs hg
  have choosePos (z : RootCodes.Z3) (hz : z∈posSet k) :
      ∃ w∈live C p, aligned (put r z) (normal C w) := by
    have mem : put r z∈rootsAt C p := by
      rw [exactR]; exact ⟨z,by simpa [signed] using Or.inl (List.mem_toFinset.mp hz) ,rfl⟩
    obtain ⟨⟨w,al⟩,hit⟩ := mem
    refine ⟨w,(live_iff C p w).mpr ?_,al⟩
    change lor (normal C w) (unitLift p)=0
    rcases al with e|e
    · rwa [e] at hit
    · simpa [e,lor_neg_left] using hit
  choose pick hp ha using choosePos
  have onto (w) (hw : w∈live C p) : ∃ z, ∃ hz : z∈posSet k, pick z hz=w := by
    have h : normal C w∈rootsAt C p := ⟨⟨w,Or.inl rfl⟩,(live_iff C p w).mp hw⟩
    rw [exactR] at h
    obtain ⟨z,mem,eq⟩ := h
    rcases List.mem_append.mp (List.mem_toFinset.mp mem) with first|neg
    · let hz : z∈posSet k := List.mem_toFinset.mpr first
      exact ⟨z,hz,walls_unique C (aligned_comp (aligned_symm (ha z hz)) (Or.inl eq))⟩
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp neg
      let hh : x∈posSet k := List.mem_toFinset.mpr hx
      rw [put_negate] at eq
      exact ⟨x,hh,walls_unique C (aligned_comp (aligned_symm (ha x hh)) (Or.inr (by rw [←eq,neg_neg])))⟩
  constructor
  · intro Y
    exact ⟨fun reg z hz => (aligned_off (ha z hz)).2 (reg _ (hp z hz)),fun m w hw => by
      obtain ⟨z,hz,rfl⟩ := onto w hw
      exact (aligned_off (ha z hz)).1 (m z hz)⟩
  · intro Y reg
    apply Finset.sum_bij pick hp _ onto (fun a h => aligned_term (ha a h) (reg _ (hp a h)))
    intro x hx y hy eq
    have co := ha x hx
    rw [eq] at co
    rcases aligned_comp co (aligned_symm (ha y hy)) with e|e
    · exact put_inj C rs hg e
    · rw [←put_negate] at e
      have ident := put_inj C rs hg e
      have px := positive_height hx
      have py := positive_height hy
      rw [ident] at px; simp at px; linarith

theorem shell_model {p a : Point} (base : Vertex C a) (inside : flat p∈interior (nativeBody C))
    {r : Fin 3 → R4} (rs : ∀ i, r i∈rootsAt C p) {k : Shape} (hg : dataGram C r=cast3 (RootCodes.gram k)) :
    unitLift '' nearestSet (physicalSites C a) p =
      (fun Y => shellOrigin C a p+modelSum k r Y) '' {Y | modelRegular k r Y} := by
  rw [shell_lifts C base inside]
  obtain ⟨reg,eq⟩ := reindex_model C (interior_subset inside) rs hg
  ext v; constructor
  · rintro ⟨Y,h,rfl⟩; exact ⟨Y,(reg Y).mp h,congrArg (shellOrigin C a p+·) (eq Y h)⟩
  · rintro ⟨Y,h,rfl⟩; exact ⟨Y,(reg Y).mpr h,congrArg (shellOrigin C a p+·) (eq Y ((reg Y).mpr h)).symm⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.shell_model
