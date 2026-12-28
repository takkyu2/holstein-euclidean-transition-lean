module

public import Holstein.SourceOff

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas.Net

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical
variable {w : Finset V → ℝ} {z : Finset V → ℂ} {K : ℝ}


def amplify (p : ℝ) (z : Finset V → ℂ) (A : Finset V) := z A / (p:ℂ)^A.card

def token (p : ℝ) (z : Finset V → ℂ) (A : Finset V) :=
  (coin p A : ℂ) * totalC (amplify p z) A

theorem sum_token {p : ℝ} (hp : 0 < p) (z : Finset V → ℂ) :
    ∑ A, token p z A = totalC z univ := by
  have r (A : Finset V) : token p z A =
      ∑ B, (if B ⊆ A then (coin p A:ℂ) else 0) * amplify p z B := by
    simp only [token,totalC,ite_mul,zero_mul,← sum_filter,mul_sum]
    rw [show (univ.filter fun B => B ⊆ A) = A.powerset by ext; simp]
  simp_rw [r]
  rw [sum_comm,totalC,powerset_univ]
  refine sum_congr rfl fun B _ => ?_
  have t := congrArg Complex.ofReal (required (p:=p) B)
  simp only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,
    Complex.ofReal_pow] at t
  rw [← sum_mul,t,amplify,mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne'))]

omit [Fintype V] in
theorem amplify_split {p : ℝ} (h : G.distributed z) : G.distributed (amplify p z) := by
  intro A B g
  rw [amplify,amplify,amplify,h _ _ g,
      card_union_of_disjoint (Disjoint.mono_left (G.extend _) g),pow_add,div_mul_div_comm]

theorem token_bound {p : ℝ} (hp : 0 < p) (hl : p ≤ 1)
    (h : G.Light (inflate p w)) (g : G.distributed z) (k : 0 ≤ K)
    (b : ∀ C, ‖z C‖ ≤ K * (dilute*p)^C.card) (U : Finset V)
    (s : ∀ C ⊆ A, Disjoint C U → z C = (w C : ℂ)) :
    ‖token p z A‖ ≤ (2*(1+K))^U.card * ticket p w A := by
  rw [token,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coin_nn hp hl _),
    ticket,mul_left_comm]
  refine mul_le_mul_of_nonneg_left (G.totalC_le h (G.amplify_split g) k ?_ U ?_) (coin_nn hp hl _)
  · intro C
    rw [amplify,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      div_le_iff₀ (pow_pos hp _),mul_assoc,← mul_pow]
    exact b C
  intro C c l
  simp only [amplify,s C c l,inflate,Complex.ofReal_div,Complex.ofReal_pow]

end Gas.Net
end HH
