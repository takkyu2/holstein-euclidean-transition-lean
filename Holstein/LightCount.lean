module

public import Holstein.Deletion

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical

namespace Net


theorem dilute_pos : 0 < dilute := by norm_num [dilute]
theorem decay_pos : 0 < decay := by norm_num [decay]

theorem walk_mass (k : ℕ) (h : 1 ≤ k) :
    (7:ℝ)^(2*(k-1)) * (k * decay^k) ≤ 1/100 * (1/2)^k := by
  have t := decay_pos
  have p : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  refine (mul_le_mul (pow_le_pow_right₀ (show (1:ℝ) ≤ 7 by norm_num)
    (show 2*(k-1) ≤ 2*k by omega)) (mul_le_mul_of_nonneg_right p (pow_nonneg t.le k))
    (by positivity) (by positivity)).trans ?_
  rw [pow_mul,← mul_pow,← mul_pow]
  have z : (7:ℝ)^2*(2*decay) ≤ 1/100*(1/2) := by norm_num [decay]
  refine (pow_le_pow_left₀ (by positivity) z k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
    (by positivity)

theorem herd_count (i : V) (k : ℕ) :
    ((G.family i).filter (fun C => C.card = k)).card ≤ 7^(2*(k-1)) := by
  refine (card_le_card ?_).trans (walk_bound G.stars G.degree (2*(k-1)) i)
  intro C g
  obtain ⟨w,r⟩ := mem_filter.mp g
  obtain ⟨s,v⟩ := G.mem_family.mp w
  rw [← r]
  exact tour _ v s

theorem mass_limit (i : V) :
    (∑ C ∈ G.family i, C.card * decay^C.card) ≤ 1/100 := by
  have d := decay_pos
  have m := mul_le_mul_of_nonneg_left (half_sum (Fintype.card V))
    (show (0:ℝ) ≤ 1/100 by norm_num)
  rw [mul_one,mul_sum] at m
  have eq (C : Finset V) (h : C ∈ G.family i) : C.card ∈ Icc 1 (Fintype.card V) :=
    mem_Icc.mpr ⟨card_pos.mpr ⟨_,(G.mem_family.mp h).1⟩,card_le_univ _⟩
  refine le_trans ?_ m
  rw [← sum_fiberwise_of_maps_to eq]
  refine sum_le_sum fun k h => ?_
  refine le_trans ?_ (walk_mass k (mem_Icc.mp h).1)
  have r : (((G.family i).filter (fun C => C.card = k)).card:ℝ) ≤ 7^(2*(k-1)) :=
    by exact_mod_cast G.herd_count i k
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r (show 0 ≤ (k:ℝ)*decay^k by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun C g => by rw [(mem_filter.mp g).2]

end Net

end Gas
end HH
