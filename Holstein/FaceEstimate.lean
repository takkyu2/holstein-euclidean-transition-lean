module

public import Holstein.WallSeries
public import Holstein.WallTwin
public import Holstein.FaceLocate

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}

variable {X : Type} [Fintype X] {q : Dist X} {κ : ℝ}

def Detects (z : X → Z8.Box d L → ℝ) (k : ℕ)
    (H : Finset (Z8.Box d L × Z8.Box d L)) (x : X) :=
  H.card = k ∧ H ⊆ M.bad (z x)

theorem suspect_bound (u : M.dirs = axes d L) (b : d ≤ 3)
    (h : 12000 ≤ κ) (z : X → Z8.Box d L → ℝ)
    (v : ∀ H, q.prob (fun x => H ⊆ M.bad (z x)) ≤ 18^H.card * exp (-(H.card:ℝ)*κ))
    (i j t : Z8.Box d L) (k : ℕ) (w : 1 ≤ k) :
    q.prob (fun x => ∃ H ∈ M.closeSets i j t k, M.Detects z k H x) ≤
       exp (-(κ/2)) * (1/2)^k := by
  have l (H : Finset (Z8.Box d L × Z8.Box d L)) :
      q.prob (M.Detects z k H) ≤ 18^k * exp (-(k:ℝ)*κ) := by
    by_cases e : H.card = k
    · exact (q.prob_mono (Q:=fun x => H ⊆ M.bad (z x)) (fun _ _ a => a.2)).trans
        (by rw [← e];exact v _)
    apply q.bound
    intro x _
    rw [ite_eq_right (fun r => e r.1)]
    positivity
  refine (q.cover _ (M.Detects z k) (fun _ _ a => a)).trans ?_
  refine (sum_le_sum (fun H _ => l H)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have c : ((M.closeSets i j t k).card:ℝ) ≤ routes k := by
    unfold routes
    exact_mod_cast M.close_bound u b i j t k
  exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (route_pay w h)

theorem rare_difference (u : M.dirs = axes d L) (m : 2 ≤ d) (b : d ≤ 3)
    (h : 12000 ≤ κ) (z : X → Z8.Box d L → ℝ)
    (v : ∀ H, q.prob (fun x => H ⊆ M.bad (z x)) ≤ 18^H.card * exp (-(H.card:ℝ)*κ))
    (i j : Z8.Box d L) :
    q.prob (fun x => z x i ≠ z x j) ≤ exp (-(κ/2)) := by
  obtain ⟨t,r,l⟩ := M.axis_lane u m
  refine (q.cover (Icc 1 M.links.card)
    (fun k x => ∃ H ∈ M.closeSets i j t k, M.Detects z k H x)
    (fun _ _ a => M.locate u m l a)).trans ?_
  refine (sum_le_sum fun k w => M.suspect_bound u b h z v i j t k (mem_Icc.mp w).1).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (exp_pos _).le (half_sum _)

end Wall.Model
end HH
