module

public import Holstein.BandTicket

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {A Y : Type} {I : A → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    [Fintype Y] [DecidableEq Y] {l : Filter A}
    {L : ∀ a, Layer (I a) Y} {t : A → ℝ} {D b M : ℝ} {H : Op Y}


def discrepancy (L : ∀ a : A, Layer (I a) Y) (H : Op Y) (b : ℝ) (t : A → ℝ) (a : A) :=
  ∑ i, mass (pad (L a).e (squareRoot H b) i - rootT (L a) b (t a) i)

variable [Nonempty Y] (p : ∀ a, Gap (L a) D) (u : Tendsto t l (𝓝[>] 0)) (q : 0 < b)
    (w : ∀ a, ∑ i, exp (-(L a).E i) ≤ M) (e : Tendsto (fun a => effective (L a)) l (𝓝 H))
    (h : Hᵀ = H)
include p u q w e h

omit u q w e [Nonempty Y] in
theorem budget_nonneg (a : A) (b : ℝ) (t : A → ℝ) :
    0 ≤ discrepancy L H b t a ∧
      discrepancy L H b t a ≤ sumZ H b + measured L t b a - 2*budgetHS (L a) H b (t a) := by
  refine ⟨sum_nonneg fun _ _ => mass_nonneg _,?_⟩
  rw [discrepancy,hs_sub,pad_mass (L a).e.injective,mass_root h,rootT,mass_root (hamAt_T (p a) _)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (budget_le (p a) h b (t a)) (by norm_num)) _

theorem partition_limit :
    Tendsto (measured L t b) l (𝓝 (sumZ H b)) := by
  have a := (tickets p u q w e h).const_mul 2 |>.sub_const (sumZ H b)
  rw [show 2*sumZ H b - sumZ H b = sumZ H b by ring] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a (cap_limit p u q M e h)
    (Eventually.of_forall fun i => ?_) (cap_le p u q w)
  exact sub_le_iff_le_add'.mpr (sub_nonneg.mp ((budget_nonneg p h i b t).1.trans
    (budget_nonneg p h i b t).2))

theorem discrepancy_limit :
    Tendsto (discrepancy L H b t) l (𝓝 0) := by
  have g := ((partition_limit p u q w e h).const_add (sumZ H b)).sub
    ((tickets p u q w e h).const_mul 2)
  rw [show sumZ H b + sumZ H b - 2*sumZ H b = 0 by ring] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun a => (budget_nonneg p h a b t).1) (fun a => (budget_nonneg p h a b t).2)

end Schur
end HH
