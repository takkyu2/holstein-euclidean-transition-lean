module

public import Holstein.MixCell

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


def pressure (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) :=
  logZ (pulled X h) (spinBeta X c)
def occupation (c h : ℝ) := fun i : Double X =>
  Heat.prob (pulled X h) (Flow.frame (pulled X h)) (spinBeta X c) i
def vec (h : ℝ) (i : Double X) := basis X *ᵥ Flow.frame (pulled X h) i
def gibbs (c h : ℝ) (g : Vec (Double X) → ℝ) :=
  ∑ i, occupation c h i * g (vec h i)

theorem occ_sum (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) :
    ∑ i : Double X, occupation c h i = 1 := prob_sum ..

theorem occ_pos (c h : ℝ) (i : Double X) : 0 < occupation c h i := prob_pos ..

theorem vec_mass (h : ℝ) (i : Double X) : mass (vec h i) = 1 :=
  ((basis_ortho X).parseval _).trans ((complete (pulled_T X h)).1.mass_eq i)

theorem gibbs_ge {c h : ℝ} {g : Vec (Double X) → ℝ}
    (hg : ∀ y, 0 ≤ g y) : 0 ≤ gibbs c h g :=
  sum_nonneg (fun _ _ => mul_nonneg (occ_pos ..).le (hg _))

theorem pressure_eq (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) :
    pressure X c h =
      logZ (EndTrace.completeCell X (size X * J * h)) (spinBeta X c) :=
  pull_log _ (spin_sym _ _) _

variable [Nonempty X]

theorem cell_estimate (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    {c : ℝ} (hc : 0 < c) (h f : ℝ) :
    pressure X c h + c * size X * gibbs c h (defect (X:=X) c h f) ≤
    c * size X * (Δ - f + loss X) + 4 * log (size X + 1) := by
  let A := pulled X h
  let U := Flow.frame A
  let β := spinBeta X c
  let M := mix (basis X) cost
  have b : Resolves A U := complete (pulled_T X h)
  have k := variational (show Aᵀ = A from pulled_T X h) b β 1 M (mix_even ..)
  have q (i) : 1 * ev (U i) M - β * ev (U i) A =
      c * size X * (Δ - f + loss X) - c * size X * defect c h f (vec h i) := by
    have z := energy_identity _ (b.1.mass_eq i) hc h f
    have g : ev (U i) M = ev (basis X *ᵥ U i) (diagonal cost) := by
      rw [ev_diag,show M = mix (basis X) cost from rfl,mix_ev]; rfl
    rw [g,one_mul]
    change ev (basis X *ᵥ U i) (diagonal cost) - spinBeta X c * ev (U i) (pulled X h) =
      _ - _ * defect c h f (basis X *ᵥ U i)
    dsimp only at z
    linarith
  simp only [q] at k
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,prob_sum,one_mul] at k
  have e : (∑ i, Heat.prob A U β i * (c * size X * defect c h f (vec h i))) =
      c * size X * gibbs (X:=X) c h (defect c h f) := by
    rw [gibbs,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [e] at k
  have y : logZ M 1 ≤ 4 * log (size X + 1) := cost_log X
  change logZ A β + _ ≤ _
  linarith

end Macro
end HH
