module

public import Holstein.LogSlope
public import Holstein.GaugePairs

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {d m L K R : ℕ} [NeZero m] [NeZero L] {β t μ u : ℝ}


open Gauge

def volt (x : Box d L) (R : ℕ) (u : ℝ) (i : Site (Index d m L)) :=
  u * rise R (sep i.2.1 x)

theorem street_change (h : 3 ≤ L) (x : Box d L)
    (e : Edge (Index d m L)) (k : wire d m L e ≠ 0) :
    sep e.1.1 x ≤ sep e.2.1 x+1 ∧ sep e.2.1 x ≤ sep e.1.1 x+1 := by
  obtain ⟨i,j⟩ := e
  obtain ⟨s,rfl⟩ := (wire_one i j).mp ((binary _).resolve_left k)
  rcases s with t | ⟨t,b⟩
  · simp [offset]
  cases b
  · have z := sep_step h (i.1 + delta t false) x t
    rw [show i.1 + delta t false + delta t true = i.1 by
      simp [delta, Pi.single_neg]] at z
    exact z
  exact (sep_step h i.1 x t).symm

theorem volt_slow (h : 3 ≤ L) (x : Box d L) (R : ℕ)
    (e : Edge (Index d m L)) (k : wire d m L e ≠ 0) (v : 0 ≤ u) (w : u ≤ 1/2) :
    |Gauge.slope (volt x R u) e| ≤ 1 := by
  obtain ⟨a,b⟩ := street_change h x e k
  exact gradual _ _ _ a b v w

def ringFee (R : ℕ) (u : ℝ) (r : ℕ) :=
  if r ≤ R then (2*u/((r:ℝ)+1))^2 else 0

theorem square_price (h : 3 ≤ L) (x : Box d L) (R : ℕ)
    (e : Edge (Index d m L)) (k : wire d m L e ≠ 0) (u : ℝ) :
    Gauge.slope (volt x R u) e ^ 2 ≤ ringFee R u (sep e.1.1 x) := by
  obtain ⟨a,b⟩ := street_change h x e k
  change (u*rise R (sep e.1.1 x)-u*rise R (sep e.2.1 x))^2 ≤ _
  rw [← mul_sub,mul_pow]
  have q := pow_le_pow_left₀ (abs_nonneg _) (change_rise R _ _ a b) 2
  rw [sq_abs] at q
  refine (mul_le_mul_of_nonneg_left q (sq_nonneg u)).trans_eq ?_
  unfold ringFee
  split <;> ring

end Z8
end HH
