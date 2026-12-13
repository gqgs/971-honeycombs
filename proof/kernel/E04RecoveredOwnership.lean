import E04SixRealizedClasses
import NativeInvariantComponent

namespace SquareHex.MixedMoves.Marked.NativeWalls.E04
open Set Census Census.Geometry Canonical KleinFans Template Internal SquareHex.KleinNearest MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 350000

/-- Geometric evidence for one fixed mark function on the literal E04 row 3. -/
structure Realized (m : Fin 66→Bool) : Prop where
  sym : erasedSymmetric (V:=T) m
  support : supportedCuts (s:=0) (ok:=valid) m
  physical : PhysicalTiling (length true) (region (s:=0) (ok:=valid) m)
  section_eq : ∀ x : A.Label,m x.val.1=false →
    region m x∩heldPlane x=(flat '' modeledBody x)∩heldPlane x
  per_cell : ∀ x : A.Label,(corners (groupedBody m x)).Finite ∧
    recovered (groupedBody m x)=modeledBody '' {y : A.Label | cluster m x y}

theorem four_realized : Realized WordFour.mask := by
  refine ⟨WordFour.symmetric,?_,?_,?_,?_⟩
  · exact WordFour.literal_mask ▸ WordFour.support
  · exact WordFour.literal_mask ▸ WordFour.physical
  · exact retained_section WordFour.packets WordFour.P WordFour.arithmetic WordFour.codes
      WordFour.closure WordFour.sectionCheck WordFour.symmetric (WordFour.literal_mask ▸ WordFour.support)
  · exact WordFour.literal_mask ▸ WordFour.per_cell

namespace Realized
variable {m n : Fin 66→Bool}
abbrev fam (m : Fin 66→Bool) := groupFamily T 0 valid m

theorem intrinsic (M : Realized m) : allRecovered (fam m)=modelFamily T 0 valid := by
  ext B
  constructor
  · intro h
    obtain ⟨_,⟨x,rfl⟩,member⟩:=mem_iUnion₂.mp h
    obtain ⟨y,_,rfl⟩:=(M.per_cell x).2 ▸ member
    exact mem_range_self y
  · rintro ⟨x,rfl⟩
    exact mem_iUnion₂.mpr ⟨_,mem_range_self x,(M.per_cell x).2.symm ▸ ⟨x,Relation.ReflTransGen.refl,rfl⟩⟩

theorem atom_transport (M : Realized m) (g : GroupOfMotions) {N : Set (Set Point)}
    (h : push g (fam m)=N) : push g (modelFamily T 0 valid)=allRecovered N := by
  rw [←M.intrinsic]
  change (fun B : Set Point=>(representation.motion g).toEquiv '' B) '' allRecovered (fam m)=_
  rw [all_recovered_image (representation.motion g) _ ?_,←h]
  · rfl
  · rintro _ ⟨x,rfl⟩;exact (M.per_cell x).1

theorem family_range (m : Fin 66→Bool) : bodyFamily (region (s:=0) (ok:=valid) m)=fam m :=
  congrArg range (funext fun x=>flat_inj.preimage_image (groupedBody m x))

private theorem ownership {x y : A.Label} (h : fam m=fam n) :
    commonBody m x y → commonBody n x y := by
  rintro ⟨z,hx,hy⟩
  obtain ⟨u,eq⟩:=(h ▸ (mem_range_self z : groupedBody m z∈fam m) : groupedBody m z∈fam n)
  change groupedBody n u=groupedBody m z at eq
  exact ⟨u,fun _ h=>eq.ge (hx h),fun _ h=>eq.ge (hy h)⟩

theorem marks_unique (M : Realized m) (N : Realized n) (eq : fam m=fam n) : m=n := by
  funext a
  obtain ⟨x,hx⟩:=reached A.rootLabel (route a)
  have ha : x.val.1=a := hx.trans (route_ok a)
  rw [←ha]
  exact Bool.eq_iff_iff.mpr ((bit_iff_common WordFour.packets m M.sym M.support x).trans
    ((show commonBody m x (A.cross x 3) ↔ commonBody n x (A.cross x 3) from
      ⟨ownership eq,ownership eq.symm⟩).trans (bit_iff_common WordFour.packets n N.sym N.support x).symm))

theorem return_preserves (m : Fin 66→Bool) {g : GroupOfMotions} (ret : g∈A.returns) :
    push g (fam m)=fam m := by
  let y : A.Label:=⟨(0,g),ret⟩
  have pose : rootMotion A.rootLabel y=g := by change g*(1:GroupOfMotions)⁻¹=g;simp
  let ps:=Finset.univ.filter (fun p : Fin 66 × Fin 66=>p.1=p.2)
  have diag : shortChecks T T m m 0 0 ps := by
    refine ⟨by simp [ps],?_⟩
    rintro ⟨i,j⟩ h
    have eq : i=j := by simpa [ps] using h
    subst j;exact ⟨rfl,fun _=>by simp [ps]⟩
  have tr:=short_transports_unions m m A.rootLabel y diag
  rw [pose] at tr;exact tr

theorem ambient_iff (M : Realized m) (N : Realized n) (g : GroupOfMotions) :
    push g (fam m)=fam n ↔ g∈A.returns ∧ m=n := by
  constructor
  · intro h
    have atoms:=(M.atom_transport g h).trans N.intrinsic
    have ret : g∈A.returns := (E04.symmetry_iff_return _).mp (by
      rw [show E04.family=modelFamily T 0 valid from AtomicPhysical.native_family WordFour.packets];exact atoms)
    exact ⟨ret,M.marks_unique N ((return_preserves m ret).symm.trans h)⟩
  · rintro ⟨ret,rfl⟩;exact return_preserves _ ret

theorem disjoint_e01 (M : Realized m) (i : Fin 14) (g : GroupOfMotions) :
    push g (fam m)≠bodyFamily (E01.bodiesAt i) := by
  intro h
  have old : bodyFamily (E01.bodiesAt i)=nativeFamily i 0 := (E01.literal_family_eq i).trans (manuscript_family i)
  have eq := (M.atom_transport g (h.trans old)).trans (family_recovered (row_packets i) (all_convex_owners i 0))
  obtain ⟨_,_,_,c⟩:=(atomic_motion_iff WordFour.packets (row_packets i) A.rootLabel (representation.motion g) (u:=0)).mp eq
  have bound:=lower_bound c
  norm_num at bound

end Realized
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.four_realized
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.Realized.ambient_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.Realized.disjoint_e01
