module

public import Holstein.WallFreeze

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {B E : Finset (V × V)} {i j : V} {e : V × V}
variable [Fintype S] {δ K R η κ : ℝ} {r : Equiv.Perm S} {p : Dist (V → S)} {P : (V → S) → Prop}

def contrast (x : (V → S) × (V → S)) (i : V) :=
  M.dye x.1 i - M.dye x.2 i

omit [Fintype S] in
theorem contrast_cover (x : (V → S) × (V → S)) :
    M.bad (M.contrast x) ⊆ M.flaws x.1 ∪ M.flaws x.2 := by
  intro e h
  obtain ⟨g,n⟩ := mem_filter.mp h
  by_cases a : M.dye x.1 e.1 = M.dye x.1 (dst e)
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨g,fun b => n (congrArg₂ (·-·) a b)⟩))
  exact mem_union.mpr (.inl (mem_filter.mpr ⟨g,a⟩))

omit [Fintype S] [DecidableEq V] in
theorem contrast_off (w : M.FixedEnds B P) (x : (V → S) × (V → S)) (a : P x.1) (b : P x.2) :
    Disjoint (M.bad (M.contrast x)) B := by
  apply disjoint_left.mpr
  intro e h g
  obtain ⟨c,v⟩ := w.2 _ _ a b _ g
  apply (mem_filter.mp h).2
  simp [contrast,dye,c,v]

theorem pair_union (s : M.Sparse B κ p) (g : Disjoint E B) :
    (p.twin p).prob (fun x => E ⊆ M.flaws x.1 ∪ M.flaws x.2) ≤
      18^E.card * exp (-(E.card:ℝ)*κ) := by
  refine (Dist.cover _ E.powerset
    (fun A x => A ⊆ M.flaws x.1 ∧ E \ A ⊆ M.flaws x.2) ?_).trans ?_
  · intro x _ b
    exact ⟨E ∩ M.flaws x.1,mem_powerset.mpr inter_subset_left,inter_subset_right,
      fun e w => (mem_union.mp (b (mem_sdiff.mp w).1)).resolve_left fun v =>
        (mem_sdiff.mp w).2 (mem_inter.mpr ⟨(mem_sdiff.mp w).1,v⟩)⟩
  have z (A) (t : A ∈ E.powerset) : (p.twin p).prob
      (fun x => A ⊆ M.flaws x.1 ∧ E \ A ⊆ M.flaws x.2) ≤
      9^E.card * exp (-(E.card:ℝ)*κ) := by
    have l := mem_powerset.mp t
    rw [Dist.indep p p (fun x => A ⊆ M.flaws x) (fun x => E \ A ⊆ M.flaws x)]
    refine (mul_le_mul (s A (Disjoint.mono_left l g))
      (s _ (Disjoint.mono_left sdiff_subset g)) (p.prob_nn _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,← pow_add,← Real.exp_add]
    have k : A.card+(E \ A).card=E.card := by
      rw [card_sdiff_of_subset l,Nat.add_sub_of_le (card_le_card l)]
    rw [← add_mul,← neg_add,← Nat.cast_add,k]
  refine (sum_le_sum z).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_pow]
  norm_num

end Wall.Model
end HH
