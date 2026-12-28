module

public import Holstein.SchurOrder

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
    {L : Layer I Y} {D t b : ℝ}


variable (p : Gap L D) {v : Vec Y} (g : mass v = 1)
include p

theorem trial_mass (t : ℝ) (v : Vec Y) :
    mass (raisedTrial L t v) = mass v + t^2*mass (excite L v) := by
  have a : spread L.e v ⬝ᵥ excite L v = 0 := by
    rw [spread_dot L.e.injective,show excite L v ∘ L.e = 0 from funext (excite_zero p v),
      dotProduct_zero]
  simp only [raisedTrial,mass_dot,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,dotProduct_comm (excite L v) (spread L.e v),a]
  rw [← mass_dot,spread_mass L.e.injective,mass_dot]
  ring

theorem trial_identity (t : ℝ) (v : Vec Y) :
    ev (raisedTrial L t v) (hamAt L t) =
    t^2*ev v (effective L) - t^3*ev (excite L v) L.T - t^4*ev (excite L v) (diagonal L.Q) := by
  have h : (t • excite L v) ∘ L.e = 0 := funext fun j => by simp [excite_zero p]
  rw [raisedTrial,complete_square p _ _ h,sub_self,ev_scale,ev_scale,
    show ev (0:Vec I) (diagonal L.E) = 0 by simp [ev]]
  ring

include g

theorem trial_estimate (h : 0 < t) (u : t ≤ 1) :
    |ev (raisedTrial L t v) (hamAt L t)/t^2 - ev v (effective L)| ≤ t*(8*D^3) := by
  have d := p.hops.1
  have l : mass (excite L v) ≤ 4*D^2 := by simpa [g] using excite_bound p v
  have e := mul_le_mul_of_nonneg_left l d
  have a := mul_le_mul_of_nonneg_left ((p.hops.expect _).trans e) h.le
  have b := mul_le_mul_of_nonneg_left ((p.field.expect _).trans e) (sq_nonneg t)
  rw [trial_identity p,show ∀ A B C : ℝ,
    (t^2*A-t^3*B-t^4*C)/t^2-A = -(t*B)-t^2*C from fun A B C => by field_simp; ring]
  refine (abs_sub ..).trans ?_
  rw [abs_neg,abs_mul t,abs_mul (t^2),abs_of_pos h,abs_of_nonneg (sq_nonneg t)]
  linarith only [a,b,mul_le_mul_of_nonneg_right u (show 0 ≤ t*D^3 by positivity)]

end Schur
end HH
