import NativeMarkedPathTransport
import E01LiteralRecovery

namespace SquareHex.MixedMoves.Marked.NativeWalls.E01
open Set Census.Geometry SquareHex.MixedMoves.Canonical PairSearch
open Canonical.ConvexRegions.EndpointMarks Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount
open SquareHex.E01Mass.Centered.Seams
noncomputable section

namespace ReaderFamilies

def machineAt (i : Fin 14) : Machine := models (Fin.castLE (by decide : 4≤23) (presentations i).model)

def Matches {S : Type*} (T : Table S) (m : S → Bool) (s : S) (i : Fin 14) : Prop :=
  ∃ R : Reader T (machineAt i).table m (machineAt i).color, ∃ route : List I4,
    R.read (stateWalk T s route) = (machineAt i).base

private theorem state_reached {S : Type*} {T : Table S} {s : S} {v : Valid true T}
    (x : FlagLabel T s v) : ∃ route : List I4, stateWalk T s route = x.val.1 := by
  have snoc (a : S) (w : List I4) (r : I4) : stateWalk T a (w++[r])=T.next (stateWalk T a w) r := by
    induction w generalizing a with
    | nil => rfl
    | cons _ _ ih => exact ih _
  have p := (registered true T s v).system.reached_by_ranks s x
  induction p with
  | refl => exact ⟨[],rfl⟩
  | tail _ e ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨r,rfl⟩ := e
    exact ⟨w++[r],(snoc s w r).trans (congrArg (fun a=>T.next a r) hw)⟩

private theorem physical_family (i : Fin 14) :
    groupFamily (presentations i).table 0 (presentations i).valid
      (erased (presentations i).table (presentations i).word) = bodyFamily (bodiesAt i) := by
  unfold groupFamily bodyFamily
  congr 1
  funext z
  exact (flat_inj.preimage_image _).symm

theorem short_of_readers {S U A : Type*} [Fintype S] [Fintype U] {T : Table S} {V : Table U} {W : Table A}
    {m : S→Bool} {n : U→Bool} {color : A→Bool}
    (R : Reader T W m color) (D : Reader V W n color) {s u} (base : R.read s=D.read u) :
    ∃ ps, shortChecks T V m n s u ps := by
  classical
  let ps := Finset.univ.filter (fun z : S × U => R.read z.1 = D.read z.2)
  have mem (p : S × U) : p ∈ ps ↔ R.read p.1=D.read p.2 := by simp [ps]
  refine ⟨ps,(mem _).mpr base,?_⟩
  rintro ⟨p,q⟩ h
  have e := (mem _).mp h
  change R.read p=D.read q at e
  refine ⟨(R.obs p).trans ((congrArg (fun t=>(W.tag t,color t)) e).trans (D.obs q).symm),?_⟩
  intro r
  exact (mem _).mpr ((R.step p r).trans ((congrArg (fun t=>W.next t r) e).trans (D.step q r).symm))

theorem valid_of_reader {S A : Type*} {b : Bool} {T : Table S} {W : Table A}
    {m : S→Bool} {color : A→Bool} (R : Reader T W m color) (v : Valid b W)
    (back : ∀ s r, T.next (T.next s r) r=s) : Valid b T := by
  have tag (s) : T.tag s = W.tag (R.read s) := congrArg Prod.fst (R.obs s)
  have code_eq (s r) : code b T s r=code b W (R.read s) r := by simp only [code,tag,R.step]
  intro s r
  refine ⟨back s r,?_⟩
  simpa only [code_eq,tag,R.step] using (v (R.read s) r).2

/-- Both reader checks and the root route refer only to finite tables.
The new presentation can have any number of states. -/
theorem align {S : Type*} [Fintype S] {T : Table S} {m : S→Bool} {s : S} {i : Fin 14}
    (v : Valid true T) (matchRow : Matches T m s i) :
    ∃ g : GroupOfMotions, push g (groupFamily T s v m) = bodyFamily (bodiesAt i) := by
  classical
  let P := presentations i
  obtain ⟨R,route,base⟩ := matchRow
  obtain ⟨D,a,da⟩ := P.reads
  obtain ⟨y,hy⟩ := P.onto a
  let o := (registered true T s v).rootLabel
  obtain ⟨x,hx⟩ := reached o route
  have same : R.read x.val.1=D.read y.val.1 := by rw [hx,hy];exact base.trans da.symm
  obtain ⟨ps,cert⟩ := short_of_readers R D same
  exact ⟨rootMotion x y,(short_transports_unions m _ x y cert).trans (physical_family i)⟩

theorem conjugate {N M N' M' : Set (Set Point)} {a b : GroupOfMotions}
    (ha : push a N=N') (hb : push b M=M') (g : GroupOfMotions) :
    push g N=M ↔ push (b*g*a⁻¹) N'=M' := by
  have move : push (b*g*a⁻¹) N'=push b (push g N) := by
    rw [←ha,←push_mul,inv_mul_cancel_right,push_mul]
  have inj : Function.Injective (push b) := by
    intro X Y eq
    have k:=congrArg (push b⁻¹) eq
    simpa only [←push_mul,inv_mul_cancel,push_one] using k
  rw [move,←hb,inj.eq_iff]

structure Record where
  n : Nat
  table : Table (Fin n)
  root : Fin n
  mark : Fin n → Bool
  valid : Valid true table
  row : Fin 14
  readerProof : Matches table mark root row

def Record.family (P : Record) := groupFamily P.table P.root P.valid P.mark
def Record.label (P : Record) := Language.label P.row

def same (N M : Set (Set Point)) := ∃ g : GroupOfMotions, push g N=M
private theorem symm {N M} (h : same N M) : same M N := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g⁻¹,by rw [←push_mul,inv_mul_cancel,push_one]⟩
private theorem trans {N M K} (h : same N M) (j : same M K) : same N K := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨b*a,push_mul ..⟩

theorem same_iff_label (P Q : Record) : same P.family Q.family ↔ P.label=Q.label := by
  have a : same P.family (bodyFamily (bodiesAt P.row)) := align P.valid P.readerProof
  have b : same Q.family (bodyFamily (bodiesAt Q.row)) := align Q.valid Q.readerProof
  exact ⟨fun h=>(literal_congruent_iff ..).mp (trans (symm a) (trans h b)),
    fun h=>trans a (trans ((literal_congruent_iff ..).mpr h) (symm b))⟩

theorem all_transporters (P Q : Record) (x : OldFlag P.row 0) :
    ∃ a b : GroupOfMotions, ∀ g : GroupOfMotions, push g P.family = Q.family ↔
      ∃ y : OldFlag Q.row 0, (b*g*a⁻¹).val = (representation.motion (rootMotion x y)).toEquiv ∧
        ∃ ps, shortChecks (rowTable P.row) (rowTable Q.row) (ownerBit P.row) (ownerBit Q.row)
          x.val.1 y.val.1 ps := by
  obtain ⟨a,ha⟩ := align P.valid P.readerProof
  obtain ⟨b,hb⟩ := align Q.valid Q.readerProof
  exact ⟨a,b,fun g=>(conjugate ha hb g).trans (literal_transporter P.row Q.row x _)⟩

def ofPresentation (i : Fin 14) : Record where
  n := 44
  table := (presentations i).table
  root := 0
  mark := erased (presentations i).table (presentations i).word
  valid := (presentations i).valid
  row := i
  readerProof := by
    obtain ⟨R,a,ha⟩ := (presentations i).reads
    obtain ⟨x,hx⟩ := (presentations i).onto a
    obtain ⟨w,hw⟩ := state_reached x
    exact ⟨R,w,by rw [hw,hx];exact ha⟩

def ambientSetoid : Setoid Record where
  r P Q := same P.family Q.family
  iseqv := ⟨fun P=>(same_iff_label P P).mpr rfl, fun h=>symm h, fun a b=>trans a b⟩

theorem four_reader_classes : Nat.card (Quotient ambientSetoid) = 4 := by
  let f : Quotient ambientSetoid → Fin 4 := Quotient.lift Record.label (fun P Q h=>(same_iff_label P Q).mp h)
  have inject : Function.Injective f := by
    intro a b
    induction a using Quotient.inductionOn with | _ P =>
      induction b using Quotient.inductionOn with | _ Q =>
        exact fun h=>Quotient.sound ((same_iff_label P Q).mpr h)
  have surj : Function.Surjective f := by
    intro i
    refine ⟨Quotient.mk _ (ofPresentation ((![0,2,7,10] : Fin 4 → Fin 14) i)),?_⟩
    change Language.label ((![0,2,7,10] : Fin 4 → Fin 14) i) = i
    fin_cases i <;> decide +kernel
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inject,surj⟩)).trans (Nat.card_fin _)

end ReaderFamilies
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.ReaderFamilies.align
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.ReaderFamilies.all_transporters
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.ReaderFamilies.same_iff_label
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.ReaderFamilies.four_reader_classes
