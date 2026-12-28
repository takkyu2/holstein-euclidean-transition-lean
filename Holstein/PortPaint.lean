module

public import Holstein.PortChosen

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {m k : ℕ} {t : Fin k → ℝ} {v : Fin k → Letter} {c h R : ℝ}
    {M : Op (Spins (Fin m))} {x : Fin k → Fin m}

def painted (o : Option Bool) (m : ℕ) (G : Cell.Spin → ℝ) (w R : ℝ) (a : Color) (n : ℤ) :=
  readOp (Fin m) G * Port.act o (Fin m) w R a n

theorem painted_bound (o : Option Bool) [NeZero m] {G : Cell.Spin → ℝ} (e : Masked G) (p : 0 < c)
    (w : ℝ) (b : 1/3 < R) (a : Color) (j : Mesh.legal (List.ofFn t)) (h : ℝ) (v : Fin k → Letter)
    (x : Fin k → Fin m) :
    |raw c h (painted o m G w R a (-Moment.total (List.ofFn v))) t v x| ≤ 6^k := by
  have i := (masked_bnd (Fin m) e).mul (act_bound o (Fin m) w b a (-Moment.total (List.ofFn v)))
  rw [one_mul,Int.natAbs_neg] at i
  exact (raw_bound p (by positivity) i j h v x).trans
    (pow_le_pow_right₀ (by norm_num) (by simpa only [List.length_ofFn] using total_size (List.ofFn v)))

end Port
end HH
