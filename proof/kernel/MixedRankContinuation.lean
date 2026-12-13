import MixedIntrinsicPanels

/-! Recover gallery continuation from an unordered collection of physical
ranked flags. The existence of a match for each individual flag is enough;
no matching choices or preservation of side moves are supplied. -/
namespace SquareHex.MixedMoves.Marked
open Census Census.Geometry Census.Geometry.Orientation Set KleinFans Template
noncomputable section

variable {S U : Type*} {V : Table S} {Y : Table U} {s : S} {u : U} {b : Bool}
    {ok : Valid b V} {oy : Valid b Y}

def cornerMatch (g : Motion) (x : (registered b V s ok).Label) (y : (registered b Y u oy).Label) :=
  ∀ j,g.toEquiv (corner j x)=corner j y

theorem match_unique [Finite U] (packets : ∀ t r,Nonempty (Packet b Y t r))
    (g : Motion) {x : (registered b V s ok).Label} {y z : (registered b Y u oy).Label}
    (h : cornerMatch g x y) (k : cornerMatch g x z) : y=z :=
  corners_injective packets y z (fun j=>(h j).symm.trans (k j))

/-- Any two individually matched physical flags across a source panel
force the corresponding target crossing, even if the quotient has loops. -/
theorem forced_cross [Finite U] (packets : ∀ t r,Nonempty (Packet b Y t r))
    (g : Motion) (r : I4) {x : (registered b V s ok).Label} {y z : (registered b Y u oy).Label}
    (h : cornerMatch g x y) (k : cornerMatch g ((registered b V s ok).cross x r) z) : z=(registered b Y u oy).cross y r := by
  have kept (j : I4) (ne : j≠r) : corner j y∈(registered b Y u oy).placed representation (chambers b Y) z := by
    rw [←h j,←corner_stay j x r (Ne.symm ne),k j]
    exact corner_inside j z
  rcases (panel_incidence packets y z r).mp kept with eq|eq
  · subst z
    have bad := g.toEquiv.injective ((h r).trans (k r).symm)
    exact False.elim (corner_away r x (bad ▸ corner_inside r ((registered b V s ok).cross x r)))
  · exact eq

/-- Reconstruct all synchronous ranked words from unordered individual
individual with measured colors, and equality at just the two roots. -/
theorem from_unordered [Finite U] {M : Type*} (m : S→M) (n : U→M)
    (g : Motion) (packets : ∀ t r,Nonempty (Packet b Y t r))
    (individual : ∀ x : (registered b V s ok).Label,∃ z : (registered b Y u oy).Label,cornerMatch g x z ∧
      (V.tag x.val.1,m x.val.1)=(Y.tag z.val.1,n z.val.1))
    (root : cornerMatch g (registered b V s ok).rootLabel (registered b Y u oy).rootLabel) : rankAlignment g m n s u ok oy := by
  let D := observations b V s ok (fun _=>())
  let E := observations b Y u oy (fun _=>())
  have words (w : List I4) (x : (registered b V s ok).Label) (y : (registered b Y u oy).Label) (c : cornerMatch g x y) :
      let a := SquareHex.Flag.walk D x w; let d := SquareHex.Flag.walk E y w
      (V.tag a.val.1,m a.val.1)=(Y.tag d.val.1,n d.val.1) ∧ cornerMatch g a d := by
    induction w generalizing x y with
    | nil =>
      obtain ⟨z,k,colors⟩ := individual x
      obtain rfl := match_unique packets g c k
      exact ⟨colors,c⟩
    | cons r tail ih =>
      obtain ⟨z,k,_⟩ := individual ((registered b V s ok).cross x r)
      rw [forced_cross packets g r c k] at k
      exact ih ((registered b V s ok).cross x r) ((registered b Y u oy).cross y r) k
  exact fun w=>words w (registered b V s ok).rootLabel (registered b Y u oy).rootLabel root

private theorem walk_append (D : SquareHex.Flag.Data S U) (x : S) (w : List I4) (r : I4) :
    SquareHex.Flag.walk D x (w++[r])=D.next r (SquareHex.Flag.walk D x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem finite_marks_of_alignment [Fintype S] [Fintype U] {M : Type*}
    (m : S→M) (n : U→M) {g : Motion} (h : rankAlignment g m n s u ok oy) :
    ∃ pairs,shortChecks V Y m n s u pairs := by
  classical
  let paired (w : List I4) : S×U := ((wordAt V s ok w).val.1,(wordAt Y u oy w).val.1)
  let pairs := (range paired).toFinite.toFinset
  have mem (z : S×U) : z∈pairs ↔ ∃ w,paired w=z := Set.Finite.mem_toFinset _
  refine ⟨pairs,(mem _).mpr ⟨[],rfl⟩,?_⟩
  intro z hz
  obtain ⟨w,rfl⟩ := (mem z).mp hz
  refine ⟨(h w).1,fun r=>(mem _).mpr ⟨w++[r],?_⟩⟩
  dsimp only [paired,wordAt]
  rw [walk_append,walk_append]
  rfl

end
end SquareHex.MixedMoves.Marked
#print axioms SquareHex.MixedMoves.Marked.forced_cross
#print axioms SquareHex.MixedMoves.Marked.from_unordered
#print axioms SquareHex.MixedMoves.Marked.finite_marks_of_alignment
