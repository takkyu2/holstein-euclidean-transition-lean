module

public import Holstein.MixCell

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {A U : Op I}

theorem kl_one {a b : ℝ} (p : 0 ≤ a) (q : 0 < b) :
    a * (log b - log a) ≤ b - a := by
  rcases p.eq_or_lt with e|h
  · rw [← e,zero_mul,sub_zero];exact q.le
  have g := log_le_sub_one_of_pos (div_pos q h)
  rw [log_div q.ne' h.ne'] at g
  calc
    _ ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left g p
    _ = _ := by rw [mul_sub,mul_div_cancel₀ _ h.ne',mul_one]

theorem trial_lower (ha : Aᵀ = A) (u : Ortho U) (β : ℝ) (p : Vec I)
    (hp : ∀ i, 0 ≤ p i) (s : ∑ i, p i = 1) :
    -β * (∑ i, p i * ev (U i) A) - ∑ i, p i * log (p i) ≤ logZ A β := by
  have k := sum_le_sum (s:=univ) (fun i _ => kl_one (hp i) (prob_pos A U β i))
  have g (i) : log (Heat.prob A U β i) = -β * ev (U i) A - log (Z A U β) := by
    rw [Heat.prob,log_div (weight_pos ..).ne' (Z_pos ..).ne',weight,log_exp]
  simp only [g,mul_sub,sum_sub_distrib,← Finset.sum_mul,s,one_mul,prob_sum,sub_self] at k
  have v : ∑ i, p i * (-β * ev (U i) A) = -β * ∑ i, p i * ev (U i) A := by
    rw [Finset.mul_sum];exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [v] at k
  exact le_trans (show _ ≤ log (Z A U β) by linarith)
    (log_le_log (Z_pos ..) (mono_Z ha (complete ha) u id Function.injective_id
      (fun _ _ => rfl) _))

omit [Nonempty I] [DecidableEq I] in
theorem product_log (f : I → ℝ) :
    (∏ i, f i) * log (∏ i, f i) = (∏ i, f i) * ∑ i, log (f i) := by
  by_cases p : ∀ i ∈ univ, f i ≠ 0
  · rw [log_prod p]
  push Not at p
  obtain ⟨i,hi,hi'⟩ := p
  rw [prod_eq_zero hi hi',zero_mul,zero_mul]

variable {X : Type} [Fintype X] [DecidableEq X]


theorem toss_site (x : X) (r : ℝ) (g : Bool → ℝ) :
    ∑ i : GroupState X, toss r i * g (i x) = ∑ b, coin r b * g b := by
  let F (y : X) (b : Bool) := coin r b * if y = x then g b else 1
  have a (i : GroupState X) : (∏ y, F y (i y)) = toss r i * g (i x) := by
    simp only [F,Finset.prod_mul_distrib,toss]
    congr 1
    rw [prod_eq_single x]
    · simp
    · intro y _ h; simp [h]
    · simp
  rw [show (∑ i : GroupState X, toss r i * g (i x)) = ∑ i, ∏ y, F y (i y)
    from sum_congr rfl (fun i _ => (a i).symm),← Fintype.prod_sum (κ:=fun _ => Bool) F,
    prod_eq_single x]
  · simp [F]
  · intro y _ h
    simp only [F,h,↓reduceIte,mul_one,coin_sum]
  · simp

theorem toss_total (X : Type) [Fintype X] [DecidableEq X] (r : ℝ) (g : Bool → ℝ) :
    ∑ i : GroupState X, toss r i * (∑ x, g (i x)) =
    size X * ∑ b, coin r b * g b := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  simp only [toss_site,sum_const,card_univ,nsmul_eq_mul,size,Finset.mul_sum]

theorem toss_log (X : Type) [Fintype X] [DecidableEq X] (r : ℝ) :
    ∑ i : GroupState X, toss r i * log (toss r i) = -size X * Cell.entropy r := by
  have q (i : GroupState X) : toss r i * log (toss r i) = toss r i * ∑ x, log (coin r (i x)) :=
    product_log (fun x => coin r (i x))
  simp_rw [q]
  rw [toss_total X r (fun b => log (coin r b)),coin_entropy,neg_mul,mul_neg]

end Macro
end HH
