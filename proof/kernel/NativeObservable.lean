import NativeReaderCriterion
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal KleinFans Template SquareHex.KleinNearest
noncomputable section
set_option maxRecDepth 65536
variable {S U L : Type*}

inductive Decoder (L : Type*) where
  | leaf (label : L)
  | ask (path : List I4) (tag : I4) (bit : Bool) (yes no : Decoder L)

def Decoder.run (D : Decoder L) (T : Table S) (m : S→Bool) (a : S) : L :=
  match D with
  | .leaf l => l
  | .ask w t b y n =>
    let z:=stateWalk T a w
    if (T.tag z,m z)=(t,b) then y.run T m a else n.run T m a

theorem Decoder.agrees (D : Decoder L) {T : Table S} {V : Table U} {m n s t ps}
    (c : shortChecks T V m n s t ps) {a b} (ab : (a,b)∈ps) :
    D.run T m a=D.run V n b := by
  induction D with
  | leaf => rfl
  | ask w tag bit y n hy hn =>
    have same:=(c.2 _ (AtomicPhysical.observation c ab w)).1
    simp only [Decoder.run,same,hy,hn]

def Decoder.reader (D : Decoder U) {T : Table S} {V : Table U} {m n s t ps}
    (classes : ∀ b,D.run V n b=b) (c : shortChecks T V m n s t ps)
    (reach : ∀ a,∃ w,stateWalk T s w=a) : Reader T V m n := by
  have forced {a b} (ab : (a,b)∈ps) : D.run T m a=b := (D.agrees c ab).trans (classes b)
  have covers (a) : ∃ b,(a,b)∈ps := by
    obtain ⟨w,hw⟩:=reach a
    exact ⟨_,hw ▸ AtomicPhysical.observation c c.1 w⟩
  refine ⟨D.run T m,?_,?_⟩
  · intro a;obtain ⟨b,h⟩:=covers a;rw [forced h];exact (c.2 _ h).1
  · intro a r;obtain ⟨b,h⟩:=covers a;rw [forced h];exact forced ((c.2 _ h).2 r)

theorem ambient_iff_reader [Fintype S] {T : Table S} {s : S} {v : Valid true T} {m : S→Bool}
    (E : Evidence T s v m) (pk : ∀ a r,Nonempty (Packet true T a r))
    (reach : ∀ a,∃ w,stateWalk T s w=a) (k : Fin 2) (D : Decoder (Fin 66))
    (classes : ∀ b,D.run (table k) (mark k) b=b) :
    (∃ g : GroupOfMotions,push g (groupFamily T s v m)=familyAt k 0) ↔
      Nonempty (Reader T (table k) m (mark k)) := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨t,ps,c⟩:=E.forces_check pk (packets k) (realized k 0).sym (realized k 0).walls (realized k 0).intrinsic h
    exact ⟨D.reader classes c reach⟩
  · rintro ⟨R⟩
    obtain ⟨g,eq⟩:=reader_align R s 0 v (valid k) ⟨_,route_ok k _⟩
    refine ⟨g⁻¹,?_⟩
    rw [←eq,←push_mul,inv_mul_cancel,push_one]

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Decoder.reader
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.ambient_iff_reader
