module

public import Holstein.PortJoint

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {m k : ℕ} {t : Fin k → ℝ} {v : Fin k → Letter}
    (D : Book ρ₀) (a : Color) (u : ℂ) (θ : ℝ)


def partAt (D : Book ρ₀) (m : ℕ) :=
  Macro.part (cell (Fin m) (D.h m)) (spinBeta (Fin m) D.c)

def multiplier (D : Book ρ₀) (a : Color) (u : ℂ) (z : Cell.Spin) :=
  Complex.exp (u * ((z.1+z.2-zsum (peak D a):ℝ):ℂ)) / (massAtPeak D a:ℂ)

def filterOp {I : Type} [Fintype I] [DecidableEq I] (m : ℕ) (D : Book ρ₀) (a : Color) (u : ℂ) (θ : ℝ)
    (Z : I → Cell.Spin) (F : ℤ → Op I) : COp I :=
  ((partAt D m:ℂ)⁻¹) • (diagonal (fun i => multiplier D a u (Z i)) *
    ∑ n ∈ modes m, wave θ n • complexify (F n))

def probe (m : ℕ) (D : Book ρ₀) (a : Color) (u : ℂ) (θ : ℝ) :=
  filterOp m D a u θ pairZ (Port.act ρ₀ (Fin m) (wc D.x D.y) D.s.2 a)

def full (m K : ℕ) (D : Book ρ₀) (a : Color) (u : ℂ) (θ : ℝ) :=
  filterOp m D a u θ (fun i : Basis (Fin m) K => readZ (number i))
    (fun n => sectionOp (Port.uncut ρ₀ (Fin m) (wc D.x D.y) D.s.2 a n) K)

theorem compress (m K : ℕ) :
    (full m K D a u θ).submatrix (atomGround K) (atomGround K) = probe m D a u θ := by
  ext i j
  simp only [full,probe,filterOp,submatrix_apply,Matrix.smul_apply,diagonal_mul,
    Matrix.sum_apply,← act_source]
  rfl

theorem scaled (z : Cell.Spin) :
    multiplier D a u z = damped u z / anchor D a u := by
  rw [multiplier,anchor,damped,damped,mul_comm (massAtPeak D a:ℂ),← div_div,← Complex.exp_sub]
  simp only [zsum,Complex.ofReal_sub]
  congr 2
  ring

def paint (m : ℕ) (D : Book ρ₀) (a : Color) (u : ℂ) (n : ℤ) (b : Bool) :=
  complexify (painted ρ₀ m (shade b u) (wc D.x D.y) D.s.2 a n)

theorem spectrum (m : ℕ) :
    probe m D a u θ = ((partAt D m:ℂ)⁻¹) •
      ∑ n ∈ modes m, (wave θ n / anchor D a u) •
        (paint m D a u n false + Complex.I • paint m D a u n true) := by
  unfold probe filterOp
  rw [Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  ext i j
  simp only [diagonal_mul,scaled,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,paint,
    complexify,Matrix.map_apply,painted,readOp,Complex.ofReal_mul,shade,projection,
    Bool.false_eq_true,↓reduceIte]
  conv_lhs => rw [← Complex.re_add_im (damped _ _)]
  ring

end Port
end HH
