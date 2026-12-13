import E04Word8196Realization

namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords
open Set Census Census.Geometry SquareHex.KleinNearest Canonical KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 400000

def word : Fin 4→Nat := ![0,4,8192,8196]
def color : Fin 4→Fin 66→Bool := ![fun _=>false,WordFour.mask,Word8192.mask,Word8196.mask]
abbrev literal (i : Fin 4) := ConvexRegions.EndpointMarks.erased T (word i)
abbrev familyAt (i : Fin 4) := Realized.fam (literal i)

theorem binding (i : Fin 4) : literal i=color i := by
  fin_cases i
  · funext a;change Nat.testBit 0 _=false;simp
  · exact WordFour.literal_mask
  · exact Word8192.literal_mask
  · exact Word8196.literal_mask

theorem realized (i : Fin 4) : Realized (literal i) := by
  rw [binding]
  fin_cases i
  · exact zero_realized
  · exact four_realized
  · exact Word8192.realized
  · exact Word8196.realized

/-- The two observations are physical common ownership across actual lifted flags. -/
theorem ownership_at (i : Fin 4) (a : Fin 66) : ∃ x : A.Label,x.val.1=a ∧
    (commonBody (literal i) x (A.cross x 3) ↔ color i a=true) := by
  obtain ⟨x,hx⟩:=reached A.rootLabel (route a)
  have state : x.val.1=a := hx.trans (route_ok a)
  exact ⟨x,state,(bit_iff_common WordFour.packets (literal i) (realized i).sym (realized i).support x).symm.trans
    (by rw [binding,state])⟩

private theorem inject : Function.Injective literal := by
  intro i j h
  rw [binding i,binding j] at h
  exact (by decide +kernel : ∀ i j,color i 4=color j 4 → color i 55=color j 55 → i=j)
    i j (congrFun h 4) (congrFun h 55)

theorem ambient_iff (i j : Fin 4) (g : GroupOfMotions) :
    push g (familyAt i)=familyAt j ↔ g∈A.returns ∧ i=j :=
  ((realized i).ambient_iff (realized j) g).trans (and_congr_right fun _=>⟨fun h=>inject h,congrArg literal⟩)

theorem stabilizer_four (i : Fin 4) :
    Nat.card {g : GroupOfMotions // push g (familyAt i)=familyAt i ∧
      g.val (KleinFans.corner 0 A.rootLabel)=KleinFans.corner 0 A.rootLabel}=4 := by
  let p:=KleinFans.corner 0 A.rootLabel
  let e : {g : GroupOfMotions // push g (familyAt i)=familyAt i ∧ g.val p=p} ≃
      {h : E04.full // (representation.motion h.val).toEquiv p=p} :=
    ⟨fun g=>⟨⟨g.val,(E04.symmetry_iff_return _).mpr (((ambient_iff i i _).mp g.property.1).1)⟩,g.property.2⟩,
     fun h=>⟨h.val.val,(ambient_iff i i _).mpr ⟨(E04.symmetry_iff_return _).mp h.val.property,rfl⟩,h.property⟩,
     fun _=>rfl,fun _=>rfl⟩
  exact (Nat.card_congr e).trans E04.vertex_stabilizer_four

theorem disjoint_any_reader (i : Fin 4) (R : E01.ReaderFamilies.Record) (g : GroupOfMotions) :
    push g (familyAt i)≠R.family := by
  intro h
  obtain ⟨j,_,f,eq⟩:=E01.every_reader_realized R
  apply (realized i).disjoint_e01 j (f*g)
  change push (f*g) (familyAt i)=_
  rw [push_mul,h,eq]

abbrev Settings := E01.Sample ⊕ Fin 4
def settingFamily : Settings → Set (Set Point) := Sum.elim E01.sampleFamily familyAt
def classKey : Settings → Fin 4 ⊕ Fin 4 :=
  Sum.map (fun k=>Language.label (E01.referenceRow k)) id

theorem setting_iff (x y : Settings) :
    (∃ g : GroupOfMotions,push g (settingFamily x)=settingFamily y) ↔ classKey x=classKey y := by
  cases x with
  | inl x =>
    cases y with
    | inl y => simpa [classKey,settingFamily] using E01.sample_ambient_iff x y
    | inr j =>
      constructor
      · rintro ⟨g,h⟩
        apply False.elim
        apply (realized j).disjoint_e01 _ g⁻¹
        change push g⁻¹ (settingFamily (.inr j))=_
        rw [←h,←push_mul,inv_mul_cancel,push_one]
        exact E01.sample_equal x
      · intro h;cases h
  | inr i =>
    cases y with
    | inl y =>
      constructor
      · rintro ⟨g,h⟩;exact False.elim ((realized i).disjoint_e01 _ g (h.trans (E01.sample_equal y)))
      · intro h;cases h
    | inr j =>
      constructor
      · rintro ⟨g,h⟩;exact congrArg Sum.inr (((ambient_iff i j g).mp h).2)
      · intro h
        have eq : i=j := Sum.inr.inj h
        subst j;exact ⟨1,push_one _⟩

def ambientSetoid : Setoid Settings where
  r x y := ∃ g : GroupOfMotions,push g (settingFamily x)=settingFamily y
  iseqv := ⟨fun _=>(setting_iff ..).mpr rfl,fun h=>(setting_iff ..).mpr ((setting_iff ..).mp h).symm,
    fun h k=>(setting_iff ..).mpr (((setting_iff ..).mp h).trans ((setting_iff ..).mp k))⟩

theorem thirty_eight_realized_eight_classes :
    (∀ k : Settings, ∃ (I : Type) (B : I → Set Triple),
      PhysicalTiling (length true) B ∧ settingFamily k=bodyFamily B) ∧
    Nat.card Settings=38 ∧ Nat.card (Quotient ambientSetoid)=8 := by
  refine ⟨?_,by simp [Settings,E01.Sample],?_⟩
  · intro k;cases k with
    | inl j => exact ⟨_,_,E01.physical_tilings _,E01.sample_equal j⟩
    | inr i => exact ⟨_,_,(realized i).physical,(Realized.family_range _).symm⟩
  · let f : Quotient ambientSetoid → Fin 4 ⊕ Fin 4 :=
      Quotient.lift classKey (fun a b h=>(setting_iff a b).mp h)
    have inj : Function.Injective f := by
      intro a b
      induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
          exact fun h=>Quotient.sound ((setting_iff a b).mpr h)
    have surj : Function.Surjective f := by
      intro j;cases j with
      | inr i => exact ⟨Quotient.mk _ (.inr i),rfl⟩
      | inl i =>
        refine ⟨Quotient.mk _ (.inl (.inl ((![0,2,7,10] : Fin 4→Fin 14) i))),?_⟩
        change Sum.inl (Language.label ((![0,2,7,10] : Fin 4→Fin 14) i))=Sum.inl i
        fin_cases i <;> decide +kernel
    exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).trans (by simp)

end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.binding
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.realized
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.ownership_at
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.ambient_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.stabilizer_four
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.disjoint_any_reader
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.setting_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.FourWords.thirty_eight_realized_eight_classes
