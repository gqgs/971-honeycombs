import SmallMaterialTransfer
import NativeInvariantComponent
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set Census Census.Geometry Canonical KleinFans Template Internal MaterialCloud SquareHex.KleinNearest
noncomputable section
variable {S : Type*} [Fintype S] {T : Table S} {s : S} {v : Valid true T} {m : S→Bool}
/-- A realized erasure together with its literal retained facet sections. -/
structure SectionEvidence (T : Table S) (s : S) (v : Valid true T) (m : S→Bool) : Prop extends Evidence T s v m where
  section_eq : ∀ x : FlagLabel T s v,m x.val.1=false →
    region m x∩heldPlane x=(flat '' modeledBody x)∩heldPlane x

theorem sections_of_reader {U : Type*} {V : Table U} {n : U→Bool}
    (pk : ∀ a r,Nonempty (Packet true T a r)) (f : S→U)
    (tags : ∀ a,T.tag a=V.tag (f a)) (bits : ∀ a,m a=n (f a))
    (step : ∀ a r,r≠3 ∨ m a=true → f (T.next a r)=V.next (f a) r)
    {k : Nat} {D : Book k} {P : Points U k} (arith : D.Correct true)
    (check : P.Check D V n (code true V)) (sections : SectionCheck P D true V n)
    (spheres : SphereCheck P D true V) (sym : erasedSymmetric (V:=T) m)
    (seed : ∃ (u : FlagLabel T s v) (q : Point),q∈corners (groupedBody m u))
    (a : S) (routes : ∀ t,∃ w,PathVertices.walkAway T t w=a) : SectionEvidence T s v m := by
  have c:=pull_closure f tags bits step check
  have p:=pull_section f tags bits sections
  have e:=evidence_of_cloud pk arith (fun _ _=>rfl) c p (pull_spheres f tags spheres) sym seed a routes
  exact ⟨e,retained_section pk _ arith (fun _ _=>rfl) c p sym e.walls⟩

/-- Every internal gallery stays in its assigned part. At retained facets the
physical section and hence the face intersection are inherited from that part. -/
theorem assemble_sections {J : Type*} (pk : ∀ a r,Nonempty (Packet true T a r))
    (sym : erasedSymmetric (V:=T) m) (part : S→J) (mask : J→S→Bool)
    (eq : ∀ a,m a=mask (part a) a)
    (closed : ∀ a r,r≠3 ∨ m a=true → part (T.next a r)=part a)
    (proved : ∀ j,SectionEvidence T s v (mask j)) (a : S)
    (routes : ∀ t,∃ w,PathVertices.walkAway T t w=a) : SectionEvidence T s v m := by
  have agree (x : FlagLabel T s v) := component_agreement (T:=T) (m:=m) (n:=mask (part x.val.1))
    (fun b=>part b=part x.val.1) (fun b hb=>(eq b).trans (congrArg (fun j=>mask j b) hb))
    (fun b r hb allow=>(closed b r allow).trans hb) x rfl
  have walls : supportedCuts (s:=s) (ok:=v) m := by
    intro x off p hp
    exact (proved _).walls x ((eq _).symm.trans off) p ((agree x).2.le hp)
  have sections (x : FlagLabel T s v) (off : m x.val.1=false) :
      region m x∩heldPlane x=(flat '' modeledBody x)∩heldPlane x := by
    rw [region,(agree x).2];exact (proved _).section_eq x ((eq _).symm.trans off)
  refine ⟨⟨?_,sym,walls,?_⟩,sections⟩
  · refine ⟨?_,physical_cover pk _,physical_local_finiteness pk sym,?_,physical_interiors pk sym,?_⟩
    · intro x;rw [region,(agree x).2];exact (proved _).physical.cells x
    · exact fun x y _=>intersections_extreme pk sym walls (fun z off=>(sections z off).le) x y
    · exact fun _ _=>PathVertices.extreme_transitive pk m a routes
  · intro x;rw [(agree x).2,show {y : FlagLabel T s v | cluster m x y}={y | cluster (mask (part x.val.1)) x y} from Set.ext (agree x).1]
    exact (proved _).per_cell x
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.sections_of_reader
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.assemble_sections
