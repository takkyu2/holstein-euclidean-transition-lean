module

public import Holstein.PortPaint

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {m k : ℕ} {t : Fin k → ℝ} {v : Fin k → Letter} {c h R : ℝ}
    {M : Op (Spins (Fin m))} {x : Fin k → Fin m}


def report (D : Book ρ₀) (a : Color) (u : ℂ) (n : ℤ)
    (t : Fin k → ℝ) (v : Fin k → Letter) (x : Fin k → Fin m) (b : Bool) :=
  raw D.c (D.h m) (painted ρ₀ m (shade b u) (wc D.x D.y) D.s.2 a n) t v x

def result (D : Book ρ₀) (a : Color) (u : ℂ) (θ : ℝ)
    (t : Fin k → ℝ) (v : Fin k → Letter) (x : Fin k → Fin m) :=
  let n := -Moment.total (List.ofFn v)
  let f := report D a u n t v x
  if n ∈ modes m then wave θ n / anchor D a u * (f false + (f true:ℂ) * Complex.I) else 0

theorem invariant (D : Book ρ₀) (a : Color) (u : ℂ) (θ : ℝ)
    (t : Fin k → ℝ) (v : Fin k → Letter) :
    Mark.Symmetric (result (m:=m) D a u θ t v) := by
  intro p x
  have j (n : ℤ) (b : Bool) : report D a u n t v (p ∘ x) b = report D a u n t v x b := by
    refine raw_cov ?_ p _ _ _ _ _
    exact fun i => (T5.fixed_read m _ i).mul (act_fixed ρ₀ m _ _ _ _ i)
  simp only [result,j]

theorem cap [NeZero m] (D : Book ρ₀) (a : Color) (u : ℂ) (θ : ℝ)
    (j : Mesh.legal (List.ofFn t)) (v : Fin k → Letter) (x : Fin k → Fin m) :
    ‖result D a u θ t v x‖ ≤ ‖(anchor D a u)⁻¹‖ * 2 * 6^k := by
  simp only [result]
  split
  · rw [norm_mul,norm_div,wave_unit,one_div,← norm_inv,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
      Real.norm_eq_abs,two_mul]
    exact add_le_add (painted_bound ρ₀ (shade_bound _ _) D.positive (wc D.x D.y) D.latitude a j _ v x)
      (painted_bound ρ₀ (shade_bound _ _) D.positive (wc D.x D.y) D.latitude a j _ v x)
  rw [norm_zero]
  positivity

theorem other (D : Book ρ₀) (a : Color) (u : ℂ) {n : ℤ}
    (d : n ≠ -Moment.total (List.ofFn v)) (t : Fin k → ℝ)
    (x : Fin k → Fin m) (b : Bool) : report D a u n t v x b = 0 := by
  refine vanish ?_ d _ _ _ _
  have p := (diag_shift (fun i : Spins (Fin m) => shade b u (pairZ i))).mul
    (act_shift ρ₀ (Fin m) (wc D.x D.y) D.s.2 a n)
  rw [zero_add] at p
  exact p

end Port
end HH
