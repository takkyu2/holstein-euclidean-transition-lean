module

public import Holstein.SlopeZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

/-- The pressure uses excess charge. The densities in this statement
are electron counts per site, including the unit background. -/
def Corner (P : ℝ → ℝ) (q : ℝ → ℕ → ℝ) (u a b : ℝ) : Prop :=
  HasDerivWithinAt P (a-1) (Set.Iio u) u ∧
  HasDerivWithinAt P (b-1) (Set.Ioi u) u ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[<] u, ∀ᶠ n in atTop, |1+q y n-a| < ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[>] u, ∀ᶠ n in atTop, |1+q y n-b| < ε) ∧
  (∀ x < u, ∀ᶠ n in atTop, 1+q x n < 1001/1000) ∧
  (∀ x > u, ∀ᶠ n in atTop, 1799/1000 < 1+q x n) ∧
  ∀ p ∈ Set.Ioo a b, ∀ x ≠ u, P u - (p-1)*u < P x - (p-1)*x

def Gap (c z v a b : ℝ) :=
  1 ≤ a ∧ a < 1001/1000 ∧ 1799/1000 < b ∧ b < 1901/1000 ∧
  |(a-1)-z| ≤ 2*exp (-(c/20)) ∧ |(b-1)-v| ≤ 2*exp (-(c/20)) ∧
  (1-5*exp (-(c/20)))*(v-z) ≤ b-a ∧ 799/1000 ≤ b-a

def CornerAt (d m : ℕ) [NeZero m] (c t h z v : ℝ) :=
  let β := beta c m t
  ∃ P : ℝ → ℝ, (∀ μ, Tendsto (press d m t β μ) atTop (𝓝 (P μ))) ∧
    ConvexOn ℝ Set.univ P ∧ (∀ μ, P μ = P (-μ)) ∧
    (∀ n, rho d m t β 0 n = 0) ∧
    ∃ a b, Gap c z v a b ∧ Corner P (rho d m t β) (field m t h) a b

def LargeJump (d : ℕ) (c : ℝ) : Prop :=
  ∃ H z v : ℝ, H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c) ∧
    H < Δ-1/32 ∧ v = H/(Δ+1) ∧ z ∈ Set.Icc 0 (exp (-(c/32))) ∧
    v-z ∈ Set.Icc (4/5:ℝ) (9/10) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
      0 < t ∧ 1 ≤ beta c m t ∧ ∃ h ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32),
        |h-H| < η ∧ CornerAt d m c t h z v

end Z8
end HH
