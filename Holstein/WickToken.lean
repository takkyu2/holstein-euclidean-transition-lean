module

public import Holstein.WickPrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}
variable {p : ℝ} {w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ}
    {k : ℝ} {Y : Finset (Sites d L)} {l : List (Grove.Token d L)}
    {I T : Finset (Roads d L)}

variable (f : Faithful v p w)
include f

theorem Faithful.token (Q : Finset (Sites d L)) (u : Tiny D) (θ : Sites d L → ℝ) :
    (grid v L).voucher p (w (D+grad θ)) univ Q = price v p Q * exp (-energy v p w Q (D+grad θ)) := by
  let G := grid v L
  have z : G.credit p (w (D+grad θ)) Q =
      p^Q.card * exp (-energy v p w Q (D+grad θ)) := by
    rw [Net.credit,Net.combine,energy,← sum_neg_distrib,Real.exp_sum,← G.comb_power p Q,
      Net.combine,← prod_mul_distrib]
    exact prod_congr rfl fun _ t => f.charge (member t) u θ
  rw [Net.voucher,z,mul_right_comm];rfl

theorem Faithful.restore (u : Tiny D) (θ : Sites d L → ℝ) :
    (∑ Q, price v p Q * exp (-energy v p w Q (D+grad θ))) =
      Net.partition (w (D+grad θ)) univ := by
  simp only [← f.token _ u θ]
  simpa only [powerset_univ] using (f.seed (D+grad θ)).sum univ

theorem Faithful.rare (u : Tiny D) (θ : Sites d L → ℝ) (B : Finset (Sites d L))
    {r : ℝ} (g : 0 < r) (j : r ≤ 1) (m : 256*p ≤ Net.decay*r) :
    (∑ Q with B ⊆ Q, price v p Q * exp (-energy v p w Q (D+grad θ))) ≤
      r^B.card * Net.partition (w (D+grad θ)) univ := by
  simp only [← f.token _ u θ]
  simpa only [powerset_univ] using (f.seed (D+grad θ)).marked g j m univ B

end Wick
end HH
