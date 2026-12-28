module

public import Holstein.BandShift

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
    {L : Layer I Y} {D t b : ℝ}

omit [DecidableEq I] in
theorem plus (x y : Vec I) {A : Op I} (h : Aᵀ = A) :
    ev (x+y) A = ev x A + 2*((A *ᵥ x) ⬝ᵥ y) + ev y A := by
  simpa using quadratic x y 1 h

variable (p : Gap L D)
include p

theorem energy_pos (v : Vec I) : 0 ≤ ev v (diagonal L.E) := by
  rw [ev_diag]
  exact sum_nonneg fun i _ => mul_nonneg (nonneg p _) (sq_nonneg _)

theorem shift_value (v : Vec Y) (y : Vec I) (t : ℝ) :
    ev (y - t • excite L v) (diagonal L.E) =
      ev y (diagonal L.E) - 2*t*((L.T *ᵥ spread L.e v) ⬝ᵥ y) +
        t^2*ev (excite L v) (diagonal L.E) := by
  rw [sub_eq_add_neg,← neg_smul,quadratic _ _ _ (diagonal_transpose _)]
  have a : (diagonal L.E *ᵥ y) ⬝ᵥ excite L v = (L.T *ᵥ spread L.e v) ⬝ᵥ y := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, diagonal_transpose, excited p]
  rw [a]; ring

theorem complete_square (v : Vec Y) (y : Vec I) (a : y ∘ L.e = 0) (t : ℝ) :
    ev (spread L.e v+y) (hamAt L t) =
      t^2 * ev v (effective L) + ev (y-t • excite L v) (diagonal L.E) -
        t * ev y L.T - t^2 * ev y (diagonal L.Q) := by
  have e : ev (spread L.e v) L.T = 0 := by
    rw [ev,spread_dot L.e.injective,ground_T p,dotProduct_zero]
  have q : (diagonal L.Q *ᵥ spread L.e v) ⬝ᵥ y = 0 := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,diagonal_transpose,
      dotProduct_comm,spread_dot L.e.injective]
    have u : (diagonal L.Q *ᵥ y) ∘ L.e = 0 := funext fun i => by
      have s : y (L.e i) = 0 := congrFun a i
      simp [mulVec_diagonal,s]
    rw [u,dotProduct_zero]
  have g : ev (spread L.e v) (diagonal L.E) = 0 := by rw [ev,ground_zero p,dotProduct_zero]
  rw [hamAt,ev_sub,ev_sub,ev_smul,ev_smul,plus _ _ (diagonal_transpose _),plus _ _ p.symm,
    plus _ _ (diagonal_transpose _),e,q,g,ground_zero p,zero_dotProduct,shift_value p,reduced p]
  ring

end Schur
end HH
