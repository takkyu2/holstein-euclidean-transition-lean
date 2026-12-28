module

public import Holstein.TrialBand

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
    {L : Layer I Y} {D t b : ℝ}


def rootT (L : Layer I Y) (b t : ℝ) := squareRoot (hamAt L t) (b/t^2)

def ticket (L : Layer I Y) (b t : ℝ) (v : Vec Y) :=
  let z := raisedTrial L t v
  mass z * exp ((-(b/2) * (ev z (hamAt L t)/t^2)) / mass z) -
    (ev z (rootT L b t) - ev (spread L.e v) (rootT L b t))

theorem ticket_le (p : Gap L D) {v : Vec Y} (h : mass v = 1) (b t : ℝ) :
    ticket L b t v ≤ ev (spread L.e v) (rootT L b t) := by
  have z : 0 < mass (raisedTrial L t v) := by
    rw [trial_mass p,h]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (mass_nonneg _))
  have r := root_ray (complete (hamAt_T p t)) (hamAt_T p t) z (b/t^2)
  rw [show ∀ a : ℝ, -(b / t ^ 2 / 2) * a = -(b/2)*(a/t^2) by intro a; ring] at r
  unfold ticket rootT squareRoot
  dsimp only
  linarith only [r]

variable [DecidableEq Y]
def budgetHS (L : Layer I Y) (H : Op Y) (b t : ℝ) :=
  ∑ i, weight H (frame H) (b/2) i * ticket L b t (frame H i)

theorem budget_le (p : Gap L D) {H : Op Y} (h : Hᵀ = H) (b t : ℝ) :
    budgetHS L H b t ≤ hs (pad L.e (squareRoot H b)) (rootT L b t) := by
  rw [pad_hs L.e.injective,squareRoot,root,hs_mix]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (weight_pos ..).le
  have a := ticket_le p ((complete h).1.mass_eq i) b t
  rw [spread_ev L.e.injective (A:=(rootT L b t).submatrix L.e L.e) (fun _ _ => rfl)] at a
  exact a

end Schur
end HH
