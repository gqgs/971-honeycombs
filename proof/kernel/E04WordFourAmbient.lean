import E04WordFourRealization

namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
open Set Census Census.Projective Census.Geometry Canonical KleinFans Template Internal SquareHex.KleinNearest
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 350000

theorem disjoint_e01 (i : Fin 14) (g : GroupOfMotions) : push g family≠bodyFamily (E01.bodiesAt i) := by
  intro h
  have old : bodyFamily (E01.bodiesAt i)=nativeFamily i 0 := (E01.literal_family_eq i).trans (manuscript_family i)
  have eq := (recover_motion g (h.trans old)).trans (family_recovered (row_packets i) (all_convex_owners i 0))
  obtain ⟨_,_,_,c⟩:=(atomic_motion_iff packets (row_packets i) A.rootLabel (representation.motion g) (u:=0)).mp eq
  have bound:=lower_bound c
  norm_num at bound

private theorem zero_atoms : groupFamily T 0 valid (fun _=>false)=modelFamily T 0 valid := by
  exact congrArg range (funext fun x=>unmarked_model packets (fun _=>rfl) x)

private theorem bit_observed {U M : Type*} {Y : Table U} {m : Fin 66→M} {n : U→M}
    {u ps} (c : shortChecks T Y m n 0 u ps) (a : Fin 66) :
    m a=n (stateWalk Y u (route a)) := by
  have reached:=AtomicPhysical.observation c c.1 (route a)
  rw [route_ok] at reached
  exact congrArg Prod.snd (c.2 _ reached).1

private theorem nonzero_relation {m : Fin 66→Bool} (on : m 4=true) {u ps}
    (c : shortChecks T T m (fun _=>false) 0 u ps) : False := by
  have bit : m 4=false := bit_observed c 4
  exact Bool.noConfusion (on.symm.trans bit)

theorem disjoint_zero (g : GroupOfMotions) : push g family≠E04.family := by
  intro h
  have id : E04.family=groupFamily T 0 valid (fun _=>false) :=
    (AtomicPhysical.native_family packets).trans zero_atoms.symm
  have recovers : allRecovered (groupFamily T 0 valid (fun _=>false))=modelFamily T 0 valid := by
    rw [zero_atoms,AtomicPhysical.intrinsic_family]
  have comparator := transporter (Y:=T) (u:=0) (oy:=valid) (n:=fun _=>false) packets
    (fun _=>rfl) (AtomicPhysical.zero_supports packets) recovers g
  obtain ⟨y,_,ps,c⟩:=comparator.mp (h.trans id)
  have on : marks 4=true := (congrFun literal_mask 4).trans (by decide +kernel : mask 4=true)
  exact nonzero_relation on c

private theorem diagonal : ∃ ps,shortChecks T T marks marks 0 0 ps := by
  let ps:=Finset.univ.filter (fun p : Fin 66 × Fin 66=>p.1=p.2)
  refine ⟨ps,by simp [ps],?_⟩
  rintro ⟨i,j⟩ h
  have eq : i=j := by simpa [ps] using h
  subst j;exact ⟨rfl,fun _=>by simp [ps]⟩

theorem symmetry_iff_return (g : GroupOfMotions) : push g family=family ↔ g∈A.returns := by
  constructor
  · intro h
    apply (E04.symmetry_iff_return g).mp
    rw [show E04.family=modelFamily T 0 valid from AtomicPhysical.native_family packets]
    exact (recover_motion g h).trans recovered_family
  · intro ret
    let y : A.Label:=⟨(0,g),ret⟩
    have pose : rootMotion A.rootLabel y=g := by change g*(1:GroupOfMotions)⁻¹=g;simp
    have tr:=short_transports_unions marks marks A.rootLabel y diagonal.choose_spec
    rw [pose] at tr
    rw [literal_family];exact tr

theorem vertex_stabilizer_four :
    Nat.card {g : GroupOfMotions // push g family=family ∧ g.val (KleinFans.corner 0 A.rootLabel)=KleinFans.corner 0 A.rootLabel}=4 := by
  let p:=KleinFans.corner 0 A.rootLabel
  let e : {g : GroupOfMotions // push g family=family ∧ g.val p=p} ≃
      {h : E04.full // (representation.motion h.val).toEquiv p=p} :=
    ⟨fun g=>⟨⟨g.val,(E04.symmetry_iff_return _).mpr ((symmetry_iff_return _).mp g.property.1)⟩,g.property.2⟩,
     fun h=>⟨h.val.val,(symmetry_iff_return _).mpr ((E04.symmetry_iff_return _).mp h.val.property),h.property⟩,
     fun _=>rfl,fun _=>rfl⟩
  exact (Nat.card_congr e).trans E04.vertex_stabilizer_four

end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.disjoint_e01
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.disjoint_zero
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.symmetry_iff_return
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.vertex_stabilizer_four
