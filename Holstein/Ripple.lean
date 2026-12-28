module

public import Holstein.Term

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


def ripple (f : V → ℝ) (i : V) :=
  ∑ C ∈ G.family i, decay^C.card * ∑ j ∈ G.halo C, f j

theorem row (f : V → ℝ) {b : ℝ} (m : 0 ≤ b) (g : ∀ i, f i ≤ b) (i : V) :
    G.ripple f i ≤ 7/100 * b := by
  have x := decay_pos
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (G.mass_limit i)
    (show 0 ≤ 7*b by positivity)).trans_eq (by ring))
  rw [sum_mul]
  refine sum_le_sum fun C _ => ?_
  have h : ((G.halo C).card:ℝ) ≤ 7*C.card := by exact_mod_cast G.halo_size C
  have l := sum_le_sum (s:=G.halo C) fun i _ => g i
  rw [sum_const,nsmul_eq_mul] at l
  exact (mul_le_mul_of_nonneg_left (l.trans (mul_le_mul_of_nonneg_right h m))
    (pow_nonneg x.le C.card)).trans_eq (by ring)

theorem columns (f : V → ℝ) (s : ∀ i, 0 ≤ f i) :
    ∑ i, G.ripple f i ≤ 7/100 * ∑ i, f i := by
  let g := fun i => ∑ j ∈ G.stars i, f j
  have e : (∑ i, g i) ≤ 7 * ∑ i, f i := by
    have p : ∀ i, g i = ∑ j, if i ∈ G.stars j then f j else 0 := by
      intro i
      rw [← sum_filter]
      have a : (univ.filter fun j => i ∈ G.stars j) = G.stars i := by
        ext;rw [mem_filter];exact ⟨fun b => G.sym b.2,fun b => ⟨mem_univ _,G.sym b⟩⟩
      rw [a]
    simp_rw [p]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_filter,show univ.filter (· ∈ G.stars i) = G.stars i by ext;simp,
      sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree i) (s _)
  have g₀ (i) : 0 ≤ g i := sum_nonneg fun _ _ => s _
  have d := decay_pos
  have a (C : Finset V) : (∑ j ∈ G.halo C, f j) ≤ ∑ j ∈ C, g j := by
    have u (i : V) : g i = ∑ j, if j ∈ G.stars i then f j else 0 := by
      rw [← sum_filter];simp [g]
    simp_rw [u]
    rw [sum_comm]
    have r (j : V) (a : j ∈ G.halo C) : f j ≤ ∑ i ∈ C, if j ∈ G.stars i then f j else 0 := by
      obtain ⟨i,l,w⟩ := G.halo_mem.mp a
      exact le_trans (le_of_eq (ite_eq_left w).symm) (single_le_sum (f:=fun i =>
        if j ∈ G.stars i then f j else 0) (fun _ _ => by split <;> simp [s]) l)
    exact (sum_le_sum r).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => sum_nonneg fun _ _ => by split <;> simp [s])
  have p (w : Finset V → ℝ) :
      ∑ i, ∑ C ∈ G.family i, w C = ∑ C, if G.linked C then C.card * w C else 0 := by
    simp only [family,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun C _ => ?_
    by_cases v : G.linked C
    · simp only [v,and_true,ite_true]
      rw [← sum_filter]
      simp
    · simp [v]
  rw [show (7:ℝ)/100 * (∑ i, f i) = (7*∑ i, f i)*(1/100) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (by norm_num))
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (G.mass_limit i) (g₀ i))
  rw [show (∑ i, G.ripple f i) =
      ∑ C, if G.linked C then C.card * (decay^C.card*∑ j ∈ G.halo C, f j) else 0 from p _]
  simp only [family,mul_sum,sum_filter,mul_ite,mul_zero]
  rw [sum_comm (s:=univ) (t:=univ)]
  refine sum_le_sum fun C _ => ?_
  by_cases v : G.linked C
  · simp only [v,and_true,ite_true]
    rw [← sum_filter,show univ.filter (· ∈ C) = C by ext;simp,← sum_mul,← mul_sum,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (a C)
      (show (0:ℝ) ≤ C.card * decay^C.card by positivity)]
  · simp [v]

end Net

end Gas
end HH
