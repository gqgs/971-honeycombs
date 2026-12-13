import MixedFiniteSymmetries

namespace SquareHex.MixedMoves.Marked
open Set Census.Geometry KleinFans Template Relation
open private joined from MixedFiniteSymmetries
noncomputable section

private theorem liftPath {A B : Type*} {P : A → B → Prop} {e : A → A → Prop} {f : B → B → Prop}
    (step : ∀ {a c a'}, P a c → e a a' → ∃ c', f c c' ∧ P a' c')
    {a c a'} (rel : P a c) (path : ReflTransGen e a a') : ∃ c', ReflTransGen f c c' ∧ P a' c' := by
  induction path with
  | refl => exact ⟨_,.refl,rel⟩
  | tail _ edge ih =>
    obtain ⟨q,hq,rq⟩ := ih
    obtain ⟨t,ht,rt⟩ := step rq edge
    exact ⟨t,hq.tail ht,rt⟩

variable {S U : Type*} {b : Bool} {V : Table S} {Y : Table U} {s : S} {u : U}
    {ok : Valid b V} {oy : Valid b Y}

/-- A finite marked relation carries the actual unions of placed chambers.
Only the two transition tables need to be valid. Root residues can be
many-to-one, and no injective correspondence of flag labels is used. -/
theorem short_transports_unions (m : S → Bool) (n : U → Bool)
    (x : FlagLabel V s ok) (y : FlagLabel Y u oy) {ps}
    (cert : shortChecks V Y m n x.val.1 y.val.1 ps) :
    (fun B : Set Point => (representation.motion (rootMotion x y)).toEquiv '' B) ''
      groupFamily V s ok m = groupFamily Y u oy n := by
  let k := rootMotion x y
  let g := representation.motion k
  let A := registered b V s ok
  let B := registered b Y u oy
  let R (a : A.Label) (c : B.Label) := (a.val.1,c.val.1) ∈ ps ∧ k*a.val.2=c.val.2
  have start : R x y := ⟨cert.1,by simp [k,rootMotion]⟩
  have tag {a c} (h : R a c) : V.tag a.val.1 = Y.tag c.val.1 :=
    congrArg Prod.fst (cert.2 _ h.1).1
  have bit {a c} (h : R a c) : m a.val.1 = n c.val.1 := congrArg Prod.snd (cert.2 _ h.1).1
  have step {a c} (h : R a c) (r) : R (A.cross a r) (B.cross c r) := by
    have next := (cert.2 _ h.1).2 r
    have dst : V.tag (V.next a.val.1 r) = Y.tag (Y.next c.val.1 r) :=
      congrArg Prod.fst (cert.2 _ next).1
    have codes : code b V a.val.1 r=code b Y c.val.1 r := by simp [code,tag h,dst]
    refine ⟨next,?_⟩
    change k*(a.val.2*element b (code b V a.val.1 r))=c.val.2*element b (code b Y c.val.1 r)
    rw [←mul_assoc,h.2,codes]
  have tile {a c} (h : R a c) :
      g.toEquiv '' A.placed representation (chambers b V) a =
        B.placed representation (chambers b Y) c := by
    change g.toEquiv '' ((representation.motion a.val.2).toEquiv '' baseBody b (V.tag a.val.1)) = _
    rw [Set.image_image,tag h]
    change (representation.motion (k*a.val.2)).toEquiv '' _ = _
    rw [h.2]
    rfl
  have group {a c} (h : R a c) : g.toEquiv '' groupedBody m a = groupedBody n c := by
    have l {a' c' a''} (rel : R a' c') (e : stepAllowed m a' a'') :
        ∃ c'', stepAllowed n c' c'' ∧ R a'' c'' := by
      obtain ⟨r,rfl,on⟩ := e
      exact ⟨_,⟨r,rfl,(bit rel) ▸ on⟩,step rel r⟩
    have r {c' a' c''} (rel : R a' c') (e : stepAllowed n c' c'') :
        ∃ a'', stepAllowed m a' a'' ∧ R a'' c'' := by
      obtain ⟨r,rfl,on⟩ := e
      exact ⟨_,⟨r,rfl,(bit rel).symm ▸ on⟩,step rel r⟩
    ext p
    constructor
    · rintro ⟨q,⟨a',path,mem⟩,rfl⟩
      obtain ⟨c',path',rel⟩ := liftPath (P:=R) l h path
      exact ⟨c',path',(tile rel) ▸ mem_image_of_mem _ mem⟩
    · rintro ⟨c',path',mem⟩
      obtain ⟨a',path,rel⟩ := liftPath (P:=fun c a=>R a c) r h path'
      obtain ⟨q,hq,e⟩ := (tile rel).symm ▸ mem
      exact ⟨q,⟨a',path,hq⟩,e⟩
  ext K
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    obtain ⟨c,_,rel⟩ := liftPath (P:=R) (e:=A.adj) (f:=B.adj)
      (by intro a c a1 h e; obtain ⟨r,eq⟩ := e; subst a1; exact ⟨_,⟨r,rfl⟩,step h r⟩) start (joined x a)
    exact ⟨c,(group rel).symm⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨a,_,rel⟩ := liftPath (P:=fun c a=>R a c) (e:=B.adj) (f:=A.adj)
      (by intro c a c1 h e; obtain ⟨r,eq⟩ := e; subst c1; exact ⟨_,⟨r,rfl⟩,step h r⟩) start (joined y c)
    exact ⟨_,mem_range_self a,group rel⟩

theorem rooted_short_same_family (m : S → Bool) (n : U → Bool) {ps}
    (cert : shortChecks V Y m n s u ps) : groupFamily V s ok m = groupFamily Y u oy n := by
  let x := (registered b V s ok).rootLabel
  let y := (registered b Y u oy).rootLabel
  have h := short_transports_unions m n x y cert
  have one : rootMotion x y = 1 := by change (1 : GroupOfMotions) * 1⁻¹ = 1; simp
  simpa only [one,representation,OneMemClass.coe_one,Equiv.Perm.coe_one,id_eq,Set.image_id'] using h

end
end SquareHex.MixedMoves.Marked
#print axioms SquareHex.MixedMoves.Marked.short_transports_unions
#print axioms SquareHex.MixedMoves.Marked.rooted_short_same_family
