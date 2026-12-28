module

public import Holstein.KeelReal

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period
variable {ρ₀ : Option Bool} {N : ℕ} [NeZero N] {n : ℤ}
variable (S : Trial ρ₀) [NeZero S.m] (s : 2*(S.m+1) < N)
    {V : Type} [Fintype V] [DecidableEq V]
variable (a : V → Color) (u : ℝ) (f : V → ℝ) (k : V → ℤ) (z : ∀ v, k v ∈ modes 1)
    {E : Type} [Fintype E] (g : E → V × V) (q : E → ℂ)

def sample (S : Trial ρ₀) (a : V → Color) (u : ℝ) (g : E → V × V)
    (D : E → ℝ) (f : V → ℝ) :=
  (Bend.entry S g (fun e => (D e:ℂ)) (tags a u f)).re

def Fixed (N : ℕ) (H : (V → ℝ) → ℝ) :=
  ∀ f, (∑ t : V → Tri.Dial N, H (f + angles t)) = ∑ t : V → Tri.Dial N, H (angles t)

variable (D : E → ℝ)
include s

theorem fixed : Fixed N (sample S a u g D) := by
  intro l
  exact (Complex.re_sum ..).symm.trans
    ((congrArg Complex.re (constant S s a u l g (fun e => (D e:ℂ)))).trans (Complex.re_sum ..))

theorem cost (x y : V) :
    Fixed N (fun l => (1-cos (l x-l y)) * sample S a u g D l) := by
  intro l
  have y' := congrArg Complex.re
    (stability S s a u l (dipole x y) (only_one x y) g (fun e => (D e:ℂ)))
  simp only [Complex.re_sum,pair_re] at y'
  simp only [sub_mul,one_mul,sum_sub_distrib]
  exact congrArg₂ (· - ·) (fixed S s a u g D l) y'

end Keel
end HH
