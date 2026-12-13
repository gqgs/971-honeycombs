import MaterialPointRelabeling

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
open Set Census Census.Geometry SquareHex.KleinNearest Canonical KleinFans Template Internal MaterialCloud
noncomputable section
variable {S U : Type*} [Fintype S] [Fintype U] {T : Table S} {s : S} {ok : Valid true T} {m : S→Bool}

structure Evidence (T : Table S) (s : S) (v : Valid true T) (m : S→Bool) : Prop where
  physical : PhysicalTiling (length true) (region (s:=s) (ok:=v) m)
  sym : erasedSymmetric (V:=T) m
  walls : supportedCuts (s:=s) (ok:=v) m
  per_cell : ∀ x : FlagLabel T s v,(corners (groupedBody m x)).Finite ∧
    recovered (groupedBody m x)=modeledBody '' {y : FlagLabel T s v | cluster m x y}

theorem evidence_of_cloud (pk : ∀ a r,Nonempty (Packet true T a r))
    {k : Nat} {D : Book k} {P : Points S k} {letter : S→I4→Fin 22} (ar : D.Correct true)
    (codes : ∀ a r,letter a r=code true T a r) (check : P.Check D T m letter)
    (sections : SectionCheck P D true T m) (spheres : SphereCheck P D true T)
    (sym : erasedSymmetric (V:=T) m) (seed : ∃ (u : FlagLabel T s ok) (q : Point),q∈corners (groupedBody m u))
    (a : S) (routes : ∀ t,∃ w,PathVertices.walkAway T t w=a) : Evidence T s ok m :=
  ⟨tiling_of_sections pk ar codes check sections sym a routes,sym,section_supports pk ar codes check sections,
   certified_recovery pk ar codes check sections spheres sym seed a routes⟩

omit [Fintype S] in
theorem literal_family : bodyFamily (region (s:=s) (ok:=ok) m)=groupFamily T s ok m :=
  congrArg range (funext fun x=>flat_inj.preimage_image (groupedBody m x))

omit [Fintype S] in
theorem Evidence.intrinsic (E : Evidence T s ok m) : allRecovered (groupFamily T s ok m)=modelFamily T s ok := by
  ext B
  constructor
  · intro h
    obtain ⟨_,⟨x,rfl⟩,member⟩:=mem_iUnion₂.mp h
    obtain ⟨y,_,rfl⟩:=(E.per_cell x).2 ▸ member
    exact mem_range_self y
  · rintro ⟨x,rfl⟩
    exact mem_iUnion₂.mpr ⟨_,mem_range_self x,(E.per_cell x).2.symm ▸ ⟨x,Relation.ReflTransGen.refl,rfl⟩⟩

theorem Evidence.forces_check (E : Evidence T s ok m) (pk : ∀ a r,Nonempty (Packet true T a r))
    {V : Table U} {u : U} {ov : Valid true V} {n : U→Bool}
    (pv : ∀ a r,Nonempty (Packet true V a r)) (sn : erasedSymmetric (V:=V) n)
    (wn : supportedCuts (s:=u) (ok:=ov) n) (rn : allRecovered (groupFamily V u ov n)=modelFamily V u ov)
    {g : GroupOfMotions} (eq : push g (groupFamily T s ok m)=groupFamily V u ov n) :
    ∃ t ps,shortChecks T V m n s t ps := by
  let f:=representation.motion g
  have finite : ∀ B∈groupFamily T s ok m,(corners B).Finite := by
    rintro _ ⟨x,rfl⟩;exact (E.per_cell x).1
  have atoms : push g (modelFamily T s ok)=modelFamily V u ov := by
    rw [←E.intrinsic,←rn]
    exact (all_recovered_image f _ finite).trans (congrArg allRecovered eq)
  let F:=recoverCloud f pk pv (cloud_of_bodies f atoms)
  have bits (x : FlagLabel T s ok) : m x.val.1=n (F.labels x).val.1 := by
    let A:=registered true T s ok
    have c:=F.common m n eq x (A.cross x 3)
    rw [F.crosses] at c
    exact Bool.eq_iff_iff.mpr ((bit_iff_common pk m E.sym E.walls x).trans
      (c.trans (bit_iff_common pv n sn wn (F.labels x)).symm))
  exact ⟨_,F.short m n bits (registered true T s ok).rootLabel⟩

/-- Each adaptive test reads the mark and physical tag after a rank word.
Synchronous relations preserve the Boolean outcome, including at arbitrary target roots. -/
inductive Probe where
  | leaf (answer : Bool)
  | ask (walk : List I4) (tag : I4) (bit : Bool) (yes no : Probe)
def Probe.run (q : Probe) (T : Table S) (m : S→Bool) (a : S) : Bool :=
  match q with
  | .leaf x => x
  | .ask w t b yes no =>
    let z:=stateWalk T a w
    if (T.tag z,m z)=(t,b) then yes.run T m a else no.run T m a

omit [Fintype S] [Fintype U] in
theorem Probe.invariant {V : Table U} {n : U→Bool} {a u ps}
    (c : shortChecks T V m n a u ps) (q : Probe) : q.run T m a=q.run V n u := by
  induction q with
  | leaf => rfl
  | ask w t b yes no hy hn =>
    have read := (c.2 _ (AtomicPhysical.observation c c.1 w)).1
    simp only [Probe.run,read,hy,hn]

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.evidence_of_cloud
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Evidence.forces_check
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Probe.invariant
