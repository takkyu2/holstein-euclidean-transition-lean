module

public import Holstein.BandCap
public import Holstein.TrialTicket
public import Holstein.TrialRate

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

variable [Nonempty Y] (p : ∀ a, Gap (L a) D) (u : Tendsto t l (𝓝[>] 0)) (q : 0 < b)
    (w : ∀ a, ∑ i, exp (-(L a).E i) ≤ M) (e : Tendsto (fun a => effective (L a)) l (𝓝 H))
    (h : Hᵀ = H)
include p u q w e h

theorem ticket_limit {v : Vec Y} (y : mass v = 1) :
    Tendsto (fun a => ticket (L a) b (t a) v) l (𝓝 (exp (-(b/2) * ev v H))) := by
  have m := new_length p u y
  have g := (((cap_limit p u q M e h).sqrt.mul (small_move p u y)).mul
    (m.sqrt.add_const 1))
  rw [mul_zero,zero_mul] at g
  have r : Tendsto (fun a => ev (raisedTrial (L a) (t a) v) (rootT (L a) b (t a)) -
      ev (spread (L a).e v) (rootT (L a) b (t a))) l (𝓝 0) := by
    apply squeeze g
    filter_upwards [cap_le p u q w] with a d
    have f := (root_bnd (hamAt (L a) (t a)) (complete (hamAt_T (p a) (t a))).1
      (b/t a^2)).mono (sqrt_le_sqrt d)
    have z := effect f (raisedTrial (L a) (t a) v) (spread (L a).e v)
    rw [len_one ((spread_mass (L a).e.injective v).trans y)] at z
    exact z
  have j := (m.mul (((new_level p u y e).const_mul (-(b/2))).div m one_ne_zero).rexp).sub r
  rw [one_mul,div_one,sub_zero] at j
  exact j

theorem tickets :
    Tendsto (fun a => budgetHS (L a) H b (t a)) l (𝓝 (sumZ H b)) := by
  unfold budgetHS sumZ Z
  refine tendsto_finsetSum univ fun i _ => ?_
  rw [← weight_sq H (frame H) b i,sq]
  exact (ticket_limit p u q w e h ((complete h).1.mass_eq i)).const_mul _

end Schur
end HH
