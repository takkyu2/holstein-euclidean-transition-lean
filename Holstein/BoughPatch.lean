module

public import Holstein.BoughSlice

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard Period
variable {ρ₀ : Option Bool} {d L : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L) (e : 600 ≤ L)
    (S : Trial ρ₀) (a : 2 ≤ d) (t : 0 < S.t)
    (z : Period.Sites d L → Sew.Tag) {ε : ℝ} (u : Accurate S ε)
    (m : Within (radius S.D) z) (l : ∀ i, (z i).angle = 0)
variable {r : ℝ}

def tolerance (D : Book ρ₀) (δ : ℝ) :=
  Fold.accuracy (Shard.background D) (Prism.cutoff (2*major D) (δ/18))

include v h e a t u m l in
theorem mild (C : Finset (Sites d L)) (w : C.Nonempty)
    (r₀ : 0 < r) (r₁ : r ≤ 1) (j : ε * Board.charge S.D ≤ tolerance S.D r) :
    Prism.Mild (r^C.card) (fun y => note (streets d L) S z y C) := by
  let σ := fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin 6)
  let P := fun i => fixBand (d:=d) (L:=L) (σ i)
  have sep : ∀ i j, i ≠ j → ∀ x, P i x → ¬P j x := by
    intro i j ne x n
    have f : σ i ≠ σ j := fun a => ne (Fin.ext (congrArg (Fin.val (n:=6)) a))
    exact Seam.separate e f n
  have q : 18*(r/18)^C.card ≤ r^C.card := by
    have b : (18:ℝ) ≤ 18^C.card := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 18) (card_pos.mpr w)
    refine (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (r/18)^C.card)).trans_eq ?_
    rw [← mul_pow,mul_div_cancel₀ _ (by norm_num)]
  refine Prism.reconstruct P sep ?_ (by positivity) q
  exact fun i x => sliced v h e S a t z u m l C w (σ i) x (by positivity) (by linarith) j

end Bough
end HH
