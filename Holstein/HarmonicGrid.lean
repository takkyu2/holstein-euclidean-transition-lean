module

public import Holstein.HarmonicUnit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {N : ℕ} [NeZero N] {V : Type} [Fintype V] [DecidableEq V]

def waveField (n : V → ℤ) (x : V → Tri.Spin N) :=
  ∏ v, character (Tri.arg (x v).2) (n v)

def packed (R : Trial ρ₀) (n : V → ℤ) :=
  rel (split R V) (pack (fun v => coeff R (n v)))

theorem fourier (R : Trial ρ₀) [NeZero R.m] (s : 2*(R.m+1) < N)
    (u : ℝ) {n : V → ℤ} (z : ∀ v, n v ∈ modes 1) (i j : Space R V) :
    (∑ x : V → Tri.Spin N, waveField n x * ((tray R u x : ℂ) * pad R (style u ∘ x) i j)) =
      (exp (u * (numberQ i / R.m)) : ℂ) * ↑(packed R n i j) := by
  let p (v : V) (a : Tri.Spin N) := character (Tri.arg a.2) (n v) *
    ((chip R N u a.1:ℂ) * entry R u a (split R V i v) (split R V j v))
  have h (x : V → Tri.Spin N) :
      waveField n x * ((tray R u x : ℂ) * pad R (style u ∘ x) i j) = ∏ v, p v (x v) := by
    simp only [waveField,tray,Complex.ofReal_prod,p,prod_mul_distrib]
    rfl
  have g (v : V) : n v ∈ modes R.m := by
    have a := z v
    have b := NeZero.pos R.m
    simp only [modes,mem_Icc] at *
    constructor <;> omega
  have r (v : V) : ∑ a, p v a =
      (exp (u * (total (split R V i v) / R.m)) : ℂ) *
        ↑(coeff R (n v) (split R V i v) (split R V j v)) := by
    simpa only [coeff,Matrix.sum_apply,Complex.ofReal_sum,complexify,map_apply] using
      select_mode R s (g v) (z v) u (split R V i v) (split R V j v)
  simp_rw [h]
  rw [← Fintype.prod_sum p]
  simp only [r,prod_mul_distrib,← Complex.ofReal_prod,← Real.exp_sum,
    ← Finset.mul_sum,← Finset.sum_div,number_eq,packed,rel_at,pack_apply]

end Period
end HH
