module

public import Holstein.BoughSplit
public import Holstein.ShardStreets

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard
variable {ρ₀ : Option Bool}
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}

def ordinary (D : Book ρ₀) (a b : Color) (u : ℝ) :=
  Bridge.leading D.c D.x D.y D.s u (Port.face ρ₀ a) (Port.face ρ₀ b)

def price (D : Book ρ₀) (a b : Color) (u : ℂ) :=
  (ordinary D a b 0:ℂ) + if Port.face ρ₀ a = .sc ∧ Port.face ρ₀ b = .sc then
    (Bridge.stiffness D.c D.s:ℂ) * (Complex.cos u - 1) else 0

def toll (g : E → V × V) (D : Book ρ₀) (z : V → Sew.Tag) (q : E → ℂ) (i : E) :=
  Complex.exp (-price D (z (g i).1).color (z (g i).2).color (q i))

def due := draw g A Y S z q * ∏ i ∈ Y, toll g S.D z q i

def bare [Fintype E] := due g A (touch g A) S z q

theorem price_real (D : Book ρ₀) (a b : Color) (u : ℝ) :
    price D a b u = ordinary D a b u := by
  unfold price ordinary Bridge.leading
  by_cases e : Port.face ρ₀ a = .sc ∧ Port.face ρ₀ b = .sc
  · simp only [ite_eq_left e,Real.cos_zero,sub_self,mul_zero,add_zero,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_cos,Complex.ofReal_one]
  simp [e]

theorem periodic (D : Book ρ₀) (a b : Color) (u : ℝ) (n : ℤ) :
    ordinary D a b (u+n • (2*π)) = ordinary D a b u := by
  unfold ordinary Bridge.leading
  rw [(show Function.Periodic Real.cos (2*π) from Real.cos_add_two_pi).zsmul n]

theorem ordinary_bound (D : Book ρ₀) (a b : Color) (u : ℝ) :
    |ordinary D a b u| ≤ budget D := by
  have e := cost_bound D true ⟨a,0,u,none⟩ ⟨b,0,0,none⟩
  rw [Replica.fee,sub_zero] at e
  exact e

end Bough
end HH
