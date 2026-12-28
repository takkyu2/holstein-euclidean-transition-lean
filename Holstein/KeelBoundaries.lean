module

public import Holstein.KeelMarginal

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L b : ℕ} [NeZero L] [NeZero N]
    {j : d ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites d L → Color} {D F : Glow.Field d L} {x y : Sites d L}
    {O : Glow.Field d L → ℝ≥0∞} {Q X : Finset (Sites d L)}
variable [NeZero S.m] (s : Scene j N L b τ p S v)
variable {P : Wall.Dist (Tri.Config d N L)}
open scoped Classical
variable {M : Wall.Model (Sites d L) (Tri.Spin N)}

def splitEdges (M : Wall.Model (Sites d L) (Tri.Spin N)) (a : Sites d L → Color) :=
  M.links.filter fun e => a e.1 ≠ a (dst e)

omit [NeZero N] in
theorem flaws_eq (a : M.col = Prod.fst) (t : Tri.Config d N L) :
    splitEdges M (paint t) = M.flaws t := by
  ext e
  rw [M.in_flaws,splitEdges,mem_filter,a]
  rfl

include s in
theorem Scene.splits (m : Marginal S v P) (a : M.col = Prod.fst)
    (r : M.Sparse ∅ (S.D.c/10) P) :
    Canopy.Thin (mass (L:=L) j N τ p S v) (fun i => splitEdges M i.1) (S.D.c/10-10) := by
  intro E
  rw [s.prob m (fun t => E ⊆ splitEdges M t)]
  apply mul_le_mul_of_nonneg_right _ bot_le
  simp_rw [flaws_eq a]
  refine ENNReal.ofReal_le_ofReal ((r E (by simp)).trans ?_)
  have q : (9:ℝ) ≤ exp 10 := by linarith [add_one_le_exp 10]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) q _) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end Keel
end HH
