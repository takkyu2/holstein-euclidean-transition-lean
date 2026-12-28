module

public import Holstein.VacDensity
public import Holstein.CornerLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Vacancy

open Word Matrix Heat Flow Macro Z8
variable {d m : ℕ} [NeZero m] {c t h z v : ℝ}

def Doped (d m : ℕ) [NeZero m] (c t h : ℝ) :=
  ∃ δ > 0, ∀ k ∈ Set.Ioc h (Δ-1/32),
    (∀ n, 1 + rho d m t (beta c m t) (field m t k) n ≤ 2 - δ) ∧
    ∀ᶠ n in atTop, 1799/1000 < 1 + rho d m t (beta c m t) (field m t k) n

theorem doped (g : 0 < t) (b : 1 ≤ beta c m t) (p : CornerAt d m c t h z v) :
    Doped d m c t h := by
  let a := field m t Δ
  let B : ℝ := m+2*(d:ℝ)
  have o (n : ℕ) := strict (budget d m (L:=n+3) (by omega)) b t a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,l,_⟩ := p
  have q : StrictMono (field m t) :=
    fun _ _ s => mul_lt_mul_of_pos_left s (scale_pos m g)
  refine ⟨deficit (beta c m t * price B t a),(o 0).1,fun k y => ⟨fun n => ?_,l _ (q y.1)⟩⟩
  have w : rho d m t (beta c m t) (field m t k) n < rho d m t (beta c m t) a n :=
    density_strict (budget d m (L:=n+3) (by omega)) b t
      (q (by linarith [y.2]))
  have u : rho d m t (beta c m t) a n ≤ 1 - deficit (beta c m t * price B t a) := (o n).2
  linarith only [w,u]

end Vacancy
end HH
