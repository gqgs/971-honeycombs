import NativeFlagLanguageComparison
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch KleinFans Template Internal
namespace Certificates
variable {S U : Type} {T : Table S} {V : Table U} {a : S} {b : U} {f : S→Nat} {g : U→Nat}
/-- A connected product of two flag actions, with a common tag and measured facet coordinates.
The paths certify the necessity of each listed coordinate comparison. -/
structure Chart (T : Table S) (V : Table U) (f : S→Nat) (g : U→Nat) (a : S) (b : U) where
  count : Nat
  tests : Nat
  root : Fin count
  left : Fin count→S
  right : Fin count→U
  jump : Fin count→I4→Fin count
  index : Fin count→Fin tests
  lhs : Fin tests→Nat
  rhs : Fin tests→Nat
  path : Fin tests→List I4
  first : left root=a ∧ right root=b
  steps : ∀ z r,left (jump z r)=T.next (left z) r ∧ right (jump z r)=V.next (right z) r
  observation : ∀ z,T.tag (left z)=V.tag (right z) ∧ f (left z)=lhs (index z) ∧ g (right z)=rhs (index z)
  witness : ∀ i,f (stateWalk T a (path i))=lhs i ∧ g (stateWalk V b (path i))=rhs i
def maskAt (f : S→Nat) (w : Nat) (a : S) := w.testBit (f a)
def Agrees (C : Chart T V f g a b) (w z : Nat) := ∀ i,w.testBit (C.lhs i)=z.testBit (C.rhs i)
theorem Chart.exact (C : Chart T V f g a b) (w z : Nat) :
    (∃ ps,shortChecks T V (maskAt f w) (maskAt g z) a b ps) ↔ Agrees C w z := by
  classical
  constructor
  · rintro ⟨p,h⟩ i
    have v:=(h.2 _ (AtomicPhysical.observation h h.1 (C.path i))).1
    change (_,w.testBit _) = (_,z.testBit _) at v
    simpa only [(C.witness i).1,(C.witness i).2] using congrArg Prod.snd v
  · intro m
    let read (i : Fin C.count):= (C.left i,C.right i)
    let p:=Finset.univ.image read
    refine ⟨p,Finset.mem_image.mpr ⟨C.root,Finset.mem_univ _,Prod.ext C.first.1 C.first.2⟩,?_⟩
    intro t ht
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨tag,l,r⟩:=C.observation i
    refine ⟨Prod.ext tag ?_,fun j=>Finset.mem_image.mpr ⟨C.jump i j,Finset.mem_univ _,Prod.ext (C.steps i j).1 (C.steps i j).2⟩⟩
    change w.testBit (f (C.left i))=z.testBit (g (C.right i))
    rw [l,r];exact m _
/-- Nonmatching root tags after a common path rule a root out. Otherwise a
common path normalizes it to one of the recorded roots of the product action. -/
theorem root_cases {K : Type} (root : K→U) (kind : U→Option K) (path : U→List I4)
    (verified : ∀ t,match kind t with
      | none=> T.tag (stateWalk T a (path t))≠V.tag (stateWalk V t (path t))
      | some k=>stateWalk T a (path t)=a ∧ stateWalk V t (path t)=root k)
    (m : S→Bool) (n : U→Bool) :
    (∃ t ps,shortChecks T V m n a t ps) ↔ ∃ k ps,shortChecks T V m n a (root k) ps := by
  constructor
  · rintro ⟨t,ps,h⟩
    have q:=AtomicPhysical.observation h h.1 (path t)
    have v:=verified t
    cases e : kind t with
    | none=>rw [e] at v;exact False.elim (v (congrArg Prod.fst (h.2 _ q).1))
    | some k=>rw [e] at v;rw [v.1,v.2] at q;exact ⟨k,ps,q,h.2⟩
  · rintro ⟨k,ps,h⟩;exact ⟨root k,ps,h⟩
theorem physical_iff [Fintype S] [Fintype U] {s : S} {u : U} {v : Valid true T} {o : Valid true V}
    {m : S→Bool} {n : U→Bool} (x : Evidence T s v m) (y : Evidence V u o n)
    (pk : ∀ a r,Nonempty (Packet true T a r)) (pv : ∀ a r,Nonempty (Packet true V a r)) (connected : Connected V) :
    Census.FullMaps (groupFamily T s v m) (groupFamily V u o n) ↔ ∃ t ps,shortChecks T V m n s t ps := by
  constructor
  · rintro ⟨g,h⟩;exact x.forces_check pk pv y.sym y.walls y.intrinsic h
  · rintro ⟨t,ps,h⟩
    obtain ⟨p,hp⟩:=connected u t
    obtain ⟨b,hb⟩:=reached ((registered true V u o).rootLabel) p
    let a:=(registered true T s v).rootLabel
    have eq : b.val.1=t:=hb.trans hp
    exact ⟨rootMotion a b,short_transports_unions m n a b (eq ▸ h)⟩
end Certificates
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Certificates.Chart.exact
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Certificates.root_cases
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Certificates.physical_iff
