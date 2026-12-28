module

public import Holstein.BendExpress
public import Holstein.PeriodWeighted

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

open Period
variable {d L m K : ℕ} [NeZero L] [NeZero m] (h : 3 ≤ L)
    (F : Roads d L → ℝ)
open Product
variable (S : Trial ρ₀) [NeZero S.m] (v : ℝ)



def partitionQ (S : Trial ρ₀) (N : ℕ) [NeZero N] (v : ℝ) (q : Roads d L → ℂ) :=
  ∑ x : Tri.Config d N L, (tray S (v / slope S.D) x:ℂ) *
    Bend.entry S (streets d L) q (styleU S.D v ∘ x)

include h

theorem tray_sum (s : ℂ) (t : 0 < S.t) {N : ℕ} [NeZero N] (n : 2*(S.m+1) < N) :
    cutFlux (Z8.wire d S.m L) S.t (Z8.field S.m S.t (atU S v)) S.time
      (Bend.attach F S.m) S.K s =
      partitionQ S N v (Needle.route s F) := by
  rw [cutFlux,cutZ,Matrix.one_mul,← rel_trace (change (arrange d S.m L)),rel_exp,
    transport h,weighted _ (fun i => S.time * increment S v * numberQ i) ?_,partitionQ]
  · simp_rw [any_layout S _ _ _ (physical d S.m L)]
    simp only [styleU,← Complex.ofReal_div]
    simp_rw [chart S t]
    exact (integrate_tray S n (v / Period.slope S.D) _).symm
  intro i j d'
  exact holds _ _ _ _ (fun y => d' (by rw [y]))

end Bend
end HH
