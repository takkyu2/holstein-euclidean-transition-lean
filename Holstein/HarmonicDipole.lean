module

public import Holstein.HarmonicGrid

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {N : ℕ} [NeZero N] {V : Type} [Fintype V] [DecidableEq V]

def dipole (x y v : V) : ℤ :=
  (if x = v then 1 else 0) + (if y = v then -1 else 0)

omit [Fintype V] in
theorem only_one (x y v : V) : dipole x y v ∈ modes 1 := by
  unfold dipole modes
  split_ifs <;> decide

omit [NeZero N] in
theorem wave_pair (x y : V) (f : V → Tri.Spin N) :
    waveField (dipole x y) f = wave (Tri.arg (f y).2 - Tri.arg (f x).2) 1 := by
  have w (v : V) : character (Tri.arg (f v).2) (dipole x y v) =
      (if x = v then wave (Tri.arg (f v).2) (-1) else 1) *
        (if y = v then wave (Tri.arg (f v).2) 1 else 1) := by
    unfold dipole character
    split_ifs <;> simp [wave,← Complex.exp_add]
  simp only [waveField,w,prod_mul_distrib,prod_ite_eq,mem_univ,ite_true]
  rw [wave,wave,wave,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem dipole_pack (R : Trial ρ₀) {x y : V} (e : x ≠ y) :
    pack (fun v => coeff R (dipole x y v)) =
      (quantum R.D.s.2)⁻¹^2 • ((slot x (localD R))ᵀ * slot y (localD R)) := by
  have t : (slot x (localD R))ᵀ = slot x (localD R)ᵀ := by
    ext i j
    simp only [slot_place,transpose_apply,patch]
    simp [eq_comm]
  rw [t,sq,← smul_smul,← Matrix.smul_mul,← Matrix.mul_smul,← slot_smul,← slot_smul,
    ← coeff_pos,← coeff_neg,Bundle.slot,Bundle.slot,pack_mul]
  congr 1
  funext v
  unfold dipole
  split_ifs with h u u
  · exact (e (h.trans u.symm)).elim
  all_goals simp [coeff_zero]

end Period
end HH
