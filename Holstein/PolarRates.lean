module

public import Holstein.PolarTest
public import Holstein.KeelCycle

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Period
variable {d m : ℕ} [NeZero m] {c t k : ℝ}

def LowWaves (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  (∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, let L := phaseIndex n+3
    ∀ (a b : Fin d), a ≠ b → ∀ j : ℕ, 0 < j → 2*j < L →
      |ratio m c t k (transverseWave L j a b)| ≤ A * (4*(frequency L j)^2 + Ward.toll L)) ∧
    ∀ (a b : Fin d), a ≠ b → ∀ j : ℕ → ℕ, (∀ᶠ n in atTop, 0 < j n ∧ 2*j n < phaseIndex n+3) →
      Tendsto (fun n => frequency (phaseIndex n+3) (j n)) atTop (𝓝 0) →
      Tendsto (fun n => ratio m c t k (transverseWave (phaseIndex n+3) (j n) a b)) atTop (𝓝 0)

def HighWaves (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, let L := phaseIndex n+3
    ∀ (a b : Fin d), a ≠ b → ∀ j : ℕ, 0 < j → 2*j < L →
      scale m t/6 ≤ ratio m c t k (transverseWave L j a b)

theorem low_waves (p : PolarBound d m c t k) (s : Still d m c t k) : LowWaves d m c t k := by
  constructor
  · obtain ⟨A,h,q⟩ := p
    refine ⟨2*A,by positivity,?_⟩
    filter_upwards [q] with n u
    intro L a b h j w y
    have z := (wave_test d L a b h j w y).2.2.1
    have g := u (polarization a) (cosine L j b) _ (polarization_one _) (cosine_profile _ _)
    have w₀ : 0 < (L:ℝ)^d / 2 := by positivity
    rw [ratio,abs_div,z,abs_of_pos w₀,div_le_iff₀ w₀]
    exact g.trans_eq (by dsimp [L]; ring)
  intro a b h j p r
  refine s.2.1 _ _ (1/2) (by norm_num) r ?_
  filter_upwards [p] with n v
  obtain ⟨_,_,z,g⟩ := wave_test d _ a b h _ v.1 v.2
  exact ⟨g,by rw [z]; exact le_of_eq (by ring)⟩

theorem high_waves (p : Keel.Stiff d m c t k) : HighWaves d m c t k := by
  filter_upwards [p] with n u
  intro L a b h j w y
  obtain ⟨v,_,z,_⟩ := wave_test d L a b h j w y
  rw [ratio,le_div_iff₀ (by rw [z];positivity)]
  exact u _ v

end Z8
end HH
