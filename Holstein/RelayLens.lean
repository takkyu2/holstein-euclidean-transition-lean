module

public import Holstein.RelayField
public import Holstein.HeatShiftC

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Relay

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {m K : ℕ}
    (D : Book ρ₀) (a : V → Color) (θ : V → ℝ)

/-- At most one physical site of a cell is distinguished at the time-zero insertion. -/
abbrev Pick (m : ℕ) := Option (Site (Fin m))

def decode (m : ℕ) : Option (Site ℕ) → Pick m
  | none => none
  | some (b,n) => if h : n < m then some (b,⟨n,h⟩) else none

def encode : Pick m → Option (Site ℕ) := Option.map fun x => (x.1,x.2.val)

theorem decode_encode (p : Pick m) : decode m (encode p) = p := by
  cases p with
  | none => rfl
  | some x => simp [encode,decode,x.2.isLt]

def gate (p : Pick m) (t : ℝ) (i j : Basis (Fin m) K) : ℝ :=
  match p with
  | none => 1
  | some x => if (i x).1.2 = (j x).1.2 then 1 else 1+t

theorem gate_swap (p : Pick m) (t : ℝ) (i j : Basis (Fin m) K) :
    gate p t i j = gate p t j i := by
  cases p <;> simp [gate,eq_comm]

def sensor (p : Pick m) (t : ℝ) (A : COp (Basis (Fin m) K)) :=
  match p with
  | none => A
  | some x => Matrix.of fun i j => (gate (some x) t i j : ℂ) * A i j

theorem sensor_apply (p : Pick m) (t : ℝ) (A : COp (Basis (Fin m) K)) (i j) :
    sensor p t A i j = (gate p t i j : ℂ) * A i j := by
  cases p <;> simp [sensor,gate]

theorem sensor_none (t : ℝ) (A : COp (Basis (Fin m) K)) : sensor none t A = A := rfl

def stripe (x : Site (Fin m)) (i : Basis (Fin m) K) := (sign (i x).1.2:ℂ)

theorem sensor_identity (x : Site (Fin m)) (t : ℝ) (A : COp (Basis (Fin m) K)) :
    sensor (some x) t A =
      ((1+t/2:ℝ):ℂ) • A + ((-(t/2):ℝ):ℂ) •
        (diagonal (stripe x) * A * diagonal (stripe x)) := by
  ext i j
  simp only [sensor_apply,gate,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_diagonal,
    diagonal_mul,stripe,sign]
  cases (i x).1.2 <;> cases (j x).1.2 <;> simp <;> ring

theorem sensor_bound {A : COp (Basis (Fin m) K)} {b t : ℝ} (p : Pick m)
    (d : OpBound A b) (u : 0 < t) (v : t ≤ 1) : OpBound (sensor p t A) (2*b) := by
  cases p with
  | none => exact d.mono (by linarith [d.1])
  | some x =>
    have h : OpBound (diagonal (stripe (K:=K) x)) 1 :=
      Product.op_diag _ zero_le_one (fun i => by simp [stripe,sign_abs])
    rw [sensor_identity]
    apply (Product.op_control (((Product.control_op d).scale ((1+t/2:ℝ):ℂ)).add
      ((Product.control_op ((h.mul d).mul h)).scale ((-(t/2):ℝ):ℂ)))).mono
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos (show 0 < 1+t/2 by linarith),
      abs_of_pos (half_pos u),one_mul,mul_one]
    nlinarith [d.1]

def tested (m K : ℕ) (D : Book ρ₀) (a : V → Color) (u : V → ℂ) (θ : V → ℝ)
    (p : V → Pick m) (t : ℝ) :=
  rel (joinSites V m K).symm (pack (fun v => sensor (p v) t (full m K D (a v) (u v) (θ v))))

end Relay
end HH
