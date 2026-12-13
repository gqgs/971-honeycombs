import MixedVertexCompletions

/-! Bit-sliced physical packet certificates. Natural-number bits index records.
The three fixed columns are checked once per embedded image. Its variable
rank-zero edges restrict the set of records by intersection. Unions of these
sets at each state certify all rows without enumerating row-by-state pairs. -/
namespace SquareHex.MixedMoves.Batch
open Template VertexCompletions
variable {S : Type*}

def unionBits : List Nat→Nat
  | []=>0
  | x::xs=>x ||| unionBits xs

theorem bit_union (xs : List Nat) (i : Nat) :
    (unionBits xs).testBit i=true ↔ ∃ a∈xs,a.testBit i=true := by
  induction xs with
  | nil => simp [unionBits]
  | cons a xs ih => simp [unionBits,ih]

def commonBits (full : Nat) : List Nat→Nat
  | []=>full
  | x::xs=>x &&& commonBits full xs

theorem bit_common (full : Nat) (xs : List Nat) (i : Nat) :
    (commonBits full xs).testBit i=true ↔ full.testBit i=true ∧ ∀ a∈xs,a.testBit i=true := by
  induction xs with
  | nil => simp [commonBits]
  | cons a xs ih => simp [commonBits,ih,and_left_comm]

def readColumn (i : Nat) (fallback : S) : List (S×Nat)→S
  | []=>fallback
  | (t,m)::xs=>if m.testBit i then t else readColumn i fallback xs

def disjoint : List (S×Nat)→Bool
  | []=>true
  | (_,m)::xs=>decide (m &&& unionBits (xs.map Prod.snd)=0) && disjoint xs

theorem read_of_bit (i : Nat) (fallback : S) {xs : List (S×Nat)} (ok : disjoint xs=true)
    {a : S×Nat} (inList : a∈xs) (bit : a.2.testBit i=true) : readColumn i fallback xs=a.1 := by
  induction xs with
  | nil => simp at inList
  | cons p xs ih =>
    rcases p with ⟨t,m⟩
    simp only [disjoint,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp inList with eq|mem
    · subst a; simp [readColumn,bit]
    have other : (unionBits (xs.map Prod.snd)).testBit i=true := (bit_union _ _).mpr ⟨_,List.mem_map_of_mem mem,bit⟩
    have off := congrArg (fun v : Nat=>v.testBit i) ok.1
    simp [other] at off
    simp [readColumn,off,ih ok.2 mem]

def edgeBits [DecidableEq S] (xs : List (S×Nat)) (toState : S) : Nat :=
  unionBits ((xs.filter (fun p=>p.1=toState)).map Prod.snd)

theorem read_edge [DecidableEq S] (i : Nat) (fallback toState : S) {xs : List (S×Nat)}
    (ok : disjoint xs=true) (bit : (edgeBits xs toState).testBit i=true) :
    readColumn i fallback xs=toState := by
  obtain ⟨_,m,active⟩ := (bit_union _ _).mp bit
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  have yes := List.mem_filter.mp h
  exact (read_of_bit i fallback ok yes.1 active).trans (of_decide_eq_true yes.2)

structure Image {b : Bool} (base : Table S) (r : I4) where
  size : Nat
  width : Nat
  atlas : Atlas (Fin size)
  bank : Bank (Fin size) width
  physical : Checked b atlas
  separate : Separated b atlas bank
  back : ∀ t j,j≠atlas.omitted → atlas.turn (atlas.turn t j) j=t
  held : atlas.omitted=r
  image : Fin size→S
  tags : ∀ i,atlas.tag i=base.tag (image i)
  fixed : ∀ i j,j≠atlas.omitted → j≠0 → image (atlas.turn i j)=base.next (image i) j

variable {b : Bool} {base : Table S} {r : I4} [DecidableEq S]

def Image.admits (C : Image (b:=b) base r) (cols : S→List (S×Nat)) (full : Nat) : Nat :=
  commonBits full (List.ofFn (fun i=>edgeBits (cols (C.image i)) (C.image (C.atlas.turn i 0))))

def Image.packet (C : Image (b:=b) base r) (cols : S→List (S×Nat))
    (distinct : ∀ s,disjoint (cols s)=true) (i full : Nat) (bit : (C.admits cols full).testBit i=true)
    (start : Fin C.size) :
    Packet b (withZero base (fun s=>readColumn i s (cols s))) (C.image start) r where
  size := C.size
  width := C.width
  atlas := C.atlas
  bank := C.bank
  checked := C.physical
  separated := C.separate
  back := C.back
  held := C.held
  image := C.image
  start := start
  atState := rfl
  preserves := by
    refine ⟨C.tags,?_⟩
    intro t j useRank
    by_cases h : j=0
    · subst j
      exact (read_edge i _ _ (distinct _) ((bit_common _ _ _).mp bit |>.2 _ (List.mem_ofFn.mpr ⟨t,rfl⟩))).symm
    · simpa [withZero,h] using C.fixed t j useRank h

/-- A row-independent incidence list at each state carries one material image
and a preimage of that state. The two checks are exact bitwise identities. -/
theorem all_packets (n : Nat) (cols : S→List (S×Nat)) (distinct : ∀ s,disjoint (cols s)=true)
    (atState : S→List (Σ C : Image (b:=b) base r,Fin C.size))
    (roots : ∀ s,∀ p∈atState s,p.1.image p.2=s)
    (cover : ∀ s,unionBits ((atState s).map (fun p=>p.1.admits cols (2^n-1)))=2^n-1) :
    ∀ i : Fin n,∀ s,Nonempty (Packet b (withZero base (fun a=>readColumn i.val a (cols a))) s r) := by
  intro i s
  have bit : (unionBits ((atState s).map (fun p=>p.1.admits cols (2^n-1)))).testBit i.val=true := by
    rw [cover,Nat.testBit_two_pow_sub_one]; exact decide_eq_true i.isLt
  obtain ⟨_,m,on⟩ := (bit_union _ _).mp bit
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
  exact roots s p h ▸ ⟨p.1.packet cols distinct i.val _ on p.2⟩

/-- Cache a packed eligibility mask after proving its value once. The packet
proof stays opaque during per-state bit-union reduction. -/
structure Entry (n : Nat) (rows : Fin n→Table S) (s : S) (r : I4) (b : Bool) where
  mask : Nat
  witness : ∀ i : Fin n,mask.testBit i.val=true → Nonempty (Packet b (rows i) s r)

def Image.entry (C : Image (b:=b) base r) (n : Nat) (cols : S→List (S×Nat))
    (distinct : ∀ s,disjoint (cols s)=true) (mask : Nat) (value : C.admits cols (2^n-1)=mask)
    (s : S) (start : Fin C.size) (atState : C.image start=s) :
    Entry n (fun i=>withZero base (fun a=>readColumn i.val a (cols a))) s r b where
  mask := mask
  witness i h := atState ▸ ⟨C.packet cols distinct i.val _ (value ▸ h) start⟩

omit [DecidableEq S] in
theorem entries_cover {n : Nat} {rows : Fin n→Table S} {s : S} (L : List (Entry n rows s r b))
    (cover : unionBits (L.map Entry.mask)=2^n-1) (i : Fin n) : Nonempty (Packet b (rows i) s r) := by
  have active : (unionBits (L.map Entry.mask)).testBit i.val=true := by
    rw [cover,Nat.testBit_two_pow_sub_one]; exact decide_eq_true i.isLt
  obtain ⟨_,m,on⟩ := (bit_union _ _).mp active
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
  exact p.witness i on

end SquareHex.MixedMoves.Batch
#print axioms SquareHex.MixedMoves.Batch.read_edge
#print axioms SquareHex.MixedMoves.Batch.Image.packet
#print axioms SquareHex.MixedMoves.Batch.all_packets
#print axioms SquareHex.MixedMoves.Batch.entries_cover
