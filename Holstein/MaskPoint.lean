module

public import Holstein.PeriodTickets

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {N : ℕ} [NeZero N] {V : Type} [Fintype V] [DecidableEq V]

def dialAt (a : V → Color) (y : V → Tri.Dial N) : V → Tri.Spin N :=
  fun i => (a i,y i)

def peel (V : Type) (N : ℕ) :
    ((V → Color) × (V → Tri.Dial N)) ≃ (V → Tri.Spin N) where
  toFun z := dialAt z.1 z.2
  invFun x := (fun i => (x i).1,fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def fieldMask (R : Trial ρ₀) (a : V → Color) (i : Space R V) :=
  ∏ v, portionZ ρ₀ (wc R.D.x R.D.y) (a v) (chargeZ R (split R V i v))

theorem single_color (R : Trial ρ₀) (s : 2*R.m < N) (u : ℝ) (a : Color)
    (i j : Basis (Fin R.m) R.K) :
    (∑ y : Tri.Dial N, (chip R N u a:ℂ) * entry R u (a,y) i j) =
      ((exp (u * (total i / R.m)) * portionZ ρ₀ (wc R.D.x R.D.y) a (chargeZ R i):ℝ):ℂ) *
        (1 : COp (Basis (Fin R.m) R.K)) i j := by
  rw [credit R a i j s u,ticket_zero]
  simp only [complexify,map_apply,diagonal_apply,Matrix.one_apply]
  split
  · simp only [Complex.ofReal_mul,mul_one]
  · simp

end Period
end HH
