import E04EightRealizedClasses

namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords
open Set Census Census.Geometry SquareHex.KleinNearest Canonical KleinFans Template Internal
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 350000

theorem signature (i : Fin 4) : (color i 4,color i 55)=
    (![ (false,false),(true,false),(false,true),(true,true) ] : Fin 4→Bool × Bool) i := by
  exact (by decide +kernel : ∀ j,(color j 4,color j 55)=
    (![ (false,false),(true,false),(false,true),(true,true) ] : Fin 4→Bool × Bool) j) i

/-- An on bit at a reachable state joins two geometrically distinct atoms
across the physical facet, both intrinsically recovered in one native cell. -/
theorem erased_facet (i : Fin 4) (a : Fin 66) (on : color i a=true) :
    ∃ x : A.Label,x.val.1=a ∧ groupedBody (literal i) x=groupedBody (literal i) (A.cross x 3) ∧
    (recovered (groupedBody (literal i) x)).Nontrivial := by
  obtain ⟨x,hx⟩:=reached A.rootLabel (route a)
  have state : x.val.1=a := hx.trans (route_ok a)
  let y:=A.cross x 3
  have enabled : literal i x.val.1=true := by rw [binding,state];exact on
  have path : cluster (literal i) x y := Relation.ReflTransGen.single ⟨3,rfl,Or.inr enabled⟩
  have eq:=same_region WordFour.packets (realized i).sym path
  have distinct : modeledBody x≠modeledBody y := by
    intro id
    have f := (bit_iff_common WordFour.packets (fun _=>false) (fun _=>rfl) (AtomicPhysical.zero_supports WordFour.packets) x).mpr
      (show commonBody (fun _=>false) x y from ⟨x,by rw [physical_atom WordFour.packets,unmarked_model WordFour.packets (fun _=>rfl)],
        by rw [physical_atom WordFour.packets,unmarked_model WordFour.packets (fun _=>rfl),id]⟩)
    contradiction
  refine ⟨x,state,(image_injective.mpr flat_inj) eq,?_⟩
  rw [((realized i).per_cell x).2]
  exact ⟨_,mem_image_of_mem _ (show cluster (literal i) x x from .refl),_,mem_image_of_mem _ path,distinct⟩

/-- No native body in the simultaneous erasure contains both an atom at a
lift of quotient flag 4 and an atom at any lift of quotient flag 55. -/
theorem separate_owners (x y : A.Label) (hx : x.val.1=4) (hy : y.val.1=55) :
    ¬commonBody Word8196.marks x y := by
  rw [Word8196.literal_mask]
  intro owner
  have path:=(common_iff_cluster WordFour.packets Word8196.mask Word8196.realized.sym x y).mp owner
  have stable : ∀ a r,T.tag a≠0 → r≠3 ∨ Word8196.mask a=true → T.tag (T.next a r)≠0 := by
    rw [table_eq];decide +kernel
  have start : T.tag x.val.1≠0 := by rw [hx,table_eq];decide +kernel
  have keep {z : A.Label} (p : cluster Word8196.mask x z) : T.tag z.val.1≠0 := by
    induction p with
    | refl => exact start
    | tail _ e ih =>
      obtain ⟨r,rfl,allow⟩:=e
      exact stable _ r ih allow
  apply keep path
  rw [hy,table_eq];decide +kernel

end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.signature
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.erased_facet
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.separate_owners
