module

public import Holstein.Boltzmann

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

open Phase

open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y]

theorem Dist.cover (p : Dist X) {P : X → Prop} (A : Finset I) (Q : I → X → Prop)
    (h : ∀ x, 0 < p.w x → P x → ∃ i ∈ A, Q i x) :
    p.prob P ≤ ∑ i ∈ A, p.prob (Q i) := by
  unfold Dist.prob
  rw [← p.sum A (fun x i => if Q i x then 1 else 0)]
  apply p.le
  intro x t
  by_cases r : P x
  · obtain ⟨i,g,u⟩ := h x t r
    rw [ite_eq_left r]
    exact le_trans (by rw [ite_eq_left u]) (single_le_sum
      (f:=fun i => if Q i x then (1:ℝ) else 0) (fun _ _ => by split <;> simp) g)
  rw [ite_eq_right r]
  exact sum_nonneg (fun _ _ => by split <;> simp)

theorem Dist.indep (p : Dist X) (q : Dist Y) (P : X → Prop) (Q : Y → Prop) :
    (p.twin q).prob (fun a => P a.1 ∧ Q a.2) = p.prob P * q.prob Q := by
  unfold Dist.prob
  rw [Dist.paired,mul_comm,← p.scale]
  refine p.eq fun x _ => ?_
  by_cases h : P x
  · rw [ite_eq_left h,mul_one]
    refine q.eq fun y _ => ?_
    split_ifs <;> grind
  · rw [ite_eq_right h,mul_zero]
    exact (q.eq (g:=fun _ => 0) (fun y _ => ite_eq_right fun z => h z.1)).trans (q.const _)

theorem Dist.prevalent (p : Dist X) {f : X → I} {δ : ℝ}
    (b : (p.twin p).prob (fun z => f z.1 ≠ f z.2) ≤ δ) :
    ∃ a, p.prob (fun x => f x ≠ a) ≤ δ := by
  by_contra! h
  rw [Dist.prob,Dist.paired] at b
  have g (x) : δ < p.prob (fun y => f x ≠ f y) := by
    exact (h (f x)).trans_le (p.prob_mono fun _ _ v => v.symm)
  change p.avg (fun x => p.prob (fun y => f x ≠ f y)) ≤ δ at b
  have v : ∃ x, 0 < p.w x := by
    by_contra! t
    have q := sum_nonpos (s:=univ) (fun x _ => t x)
    rw [p.total] at q
    norm_num at q
  obtain ⟨x,hx⟩ := v
  apply b.not_gt
  conv_lhs => rw [← p.const δ]
  exact sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (g y).le (p.nn y))
    ⟨x,mem_univ _,mul_lt_mul_of_pos_left (g x) hx⟩

end Wall
end HH
