module

public import Holstein.Fock09
public import Holstein.Crystal

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Heat

variable {d m L : ℕ} [NeZero m] [NeZero L]
variable {c t β : ℝ}

theorem scale_pos (m : ℕ) [NeZero m] (ht : 0 < t) : 0 < scale m t :=
  mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))) (mul_pos J_pos (sq_pos_of_pos ht))

theorem small_hopping (m : ℕ) [NeZero m] (hc : 0 < c) :
    ∃ τ > 0, ∀ t ∈ Set.Ioc (0:ℝ) τ, 1 ≤ beta c m t ∧
      beta c m t * (J*t^2) = c / m ∧ ∀ h, beta c m t * field m t h = c*h := by
  have hp : 0 < (m:ℝ) * J := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))) J_pos
  refine ⟨√(c/(m*J)),sqrt_pos.2 (div_pos hc hp),?_⟩
  intro t ht
  have hs := scale_pos m ht.1
  have ha := mul_self_le_mul_self ht.1.le ht.2
  rw [Real.mul_self_sqrt (div_pos hc hp).le,le_div_iff₀ hp] at ha
  refine ⟨(le_div_iff₀ hs).mpr ?_,?_,fun h => ?_⟩
  · unfold scale
    linarith
  · have hh := J_pos
    have ht' := ht.1
    unfold beta scale
    field_simp
  · unfold beta field
    rw [← mul_assoc,div_mul_cancel₀ _ hs.ne']

theorem half (d m : ℕ) [NeZero m] (hL : 3 ≤ L) (t : ℝ) (hb : 1 ≤ β) :
    meanCharge (wire d m L) t β 0 = 0 := by
  have hw := budget d m hL
  choose f C S g using fun x => gibbs hw hb t x
  exact (meanCharge_eq hw hb (g 0)).trans (thermal_half hw symmetry hb g)

theorem finite_density (d m : ℕ) [NeZero m] (hL : 3 ≤ L) (t : ℝ) (hb : 1 ≤ β)
    (μ : ℝ) : |meanCharge (wire d m L) t β μ| < 1 := by
  have hw := budget d m hL
  have bd (x : ℝ) : |meanCharge (wire d m L) t β x| ≤ 1 := by
    obtain ⟨r,C,S,g⟩ := gibbs hw hb t x
    rw [meanCharge_eq hw hb g]
    exact g.bounds
  have a := density_strict hw hb t
  exact abs_lt.mpr ⟨lt_of_le_of_lt (abs_le.mp (bd (μ-1))).1 (a (by linarith)),
    lt_of_lt_of_le (a (by linarith)) (abs_le.mp (bd (μ+1))).2⟩

theorem finite_z8 (d m : ℕ) [NeZero m] (hL : 3 ≤ L) (t : ℝ) (hb : 1 ≤ β) :
    let w := wire d m L
    Crystal d m L ∧ meanCharge w t β 0 = 0 ∧
    StrictMono (meanCharge w t β) ∧ ∀ μ,
      |meanCharge w t β μ| < 1 ∧ free w t β μ = free w t β (-μ) ∧
      HasDerivAt (free w t β) (meanCharge w t β μ) μ ∧
      ∃ C S, Gibbs w t β μ (meanCharge w t β μ) C S := by
  have hw := budget d m hL
  refine ⟨crystal d m hL,half d m hL t hb,density_strict hw hb t,fun μ =>
    ⟨finite_density d m hL t hb μ,free_even hw symmetry hb t μ, free_deriv hw hb t μ,?_⟩⟩
  obtain ⟨r,C,S,g⟩ := gibbs hw hb t μ
  exact ⟨C,S,by rw [meanCharge_eq hw hb g]; exact g⟩

end Z8
end HH
