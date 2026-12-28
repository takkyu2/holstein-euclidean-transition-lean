module

public import Holstein.BendChemical
public import Holstein.BendWire
public import Holstein.NeedleLedger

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


include h

theorem transport (s : ℂ) :
    rel (change (arrange d S.m L))
      (Product.generator S.K (Z8.wire d S.m L) S.t (Z8.field S.m S.t (atU S v))
        S.time (peierls (Bend.attach F S.m) s)) =
    diagonal (fun i => (↑(S.time * increment S v * numberQ i):ℂ)) +
      matrix S (streets d L) (Needle.route s F) (physical d S.m L) := by
  rw [Period.offset,separate,rename_add,rename_add,rel_scale,rename_real,rel_scale,deviation h,
    ← refH,transported S h d,rel_diagonal,matrix]
  refine congrArg (· + _) (congrArg diagonal ?_)
  funext i
  have q : total (change (arrange d S.m L) i) = numberQ i := by
    exact (Fintype.sum_equiv (arrange d S.m L) _ _ fun w => by rw [change_here]).symm
  rw [q]

theorem physical_sum (S : Run) [NeZero S.m] (v : ℝ) (s : ℂ) (t : 0 < S.t) {N : ℕ} [NeZero N] (n : 2*S.m < N) :
    cutFlux (Z8.wire d S.m L) S.t (Z8.field S.m S.t (atU S v)) S.time
      (Bend.attach F S.m) S.K s =
      Needle.principal S N v (Needle.route s F) := by
  rw [cutFlux,cutZ,Matrix.one_mul,← rel_trace (change (arrange d S.m L)),rel_exp,
    transport h,weighted _ (fun i => S.time * increment S v * numberQ i) ?_,Needle.principal]
  · simp_rw [any_layout S _ _ _ (physical d S.m L)]
    simp only [styleU,← Complex.ofReal_div]
    simp_rw [chart S t]
    exact (integrate_trace S n (v / Period.slope S.D) _).symm
  intro i j d'
  exact holds _ _ _ _ (fun y => d' (by rw [y]))

end Bend
end HH
