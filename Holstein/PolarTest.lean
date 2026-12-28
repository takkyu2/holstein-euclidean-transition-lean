module

public import Holstein.PolarMean

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Period
variable {d L k : ℕ} [NeZero L]

omit [NeZero L] in
theorem polarization_one (a i : Fin d) : |polarization a i| ≤ 1 := by
  unfold polarization
  split <;> norm_num

theorem wave_free {a b : Fin d} (h : a ≠ b) (k : ℕ) :
    transverse (transverseWave L k a b) := by
  intro p
  rw [Fintype.sum_prod_type]
  simp only [Ward.diff,streets,transverseWave,Ward.polar,polarization,ite_mul,one_mul,
    zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,sub_mul,Finset.sum_sub_distrib]
  refine sub_eq_zero.mpr (Fintype.sum_equiv
    (Equiv.addRight (Period.shift a : Sites d L)).symm _ _ (fun x => ?_))
  simp [cosine,Period.shift,delta,Ne.symm h]

theorem wave_flat (a b : Fin d) (k : ℕ) :
    Ward.Flat (transverseWave L k a b) (frequency L k) := by
  have p := cosine_profile (L:=L) k b
  refine ⟨p.1,fun e => ?_,fun x y i => ?_⟩
  · rw [transverseWave,Ward.polar,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (polarization_one _ _)).trans (p.2.1 _)
  rw [transverseWave,Ward.polar,Ward.polar,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (polarization_one _ _)).trans (p.2.2 x y)

def WaveTest (d L : ℕ) [NeZero L] :=
  ∀ (a b : Fin d), a ≠ b → ∀ j : ℕ, 0 < j → 2*j < L →
    let F := transverseWave L j a b
    transverse F ∧ (∑ i, F i) = 0 ∧ intensity F = (L:ℝ)^d/2 ∧
      Ward.Flat F (frequency L j)

theorem wave_test (d L : ℕ) [NeZero L] : WaveTest d L := by
  intro a b h j hj q
  refine ⟨wave_free h j,?_,?_,wave_flat ..⟩
  · rw [Fintype.sum_prod_type]
    simpa [transverseWave,Ward.polar,polarization,ite_mul] using
      cosine_sum hj (show j < L by omega) b
  · rw [intensity,Fintype.sum_prod_type]
    simpa [transverseWave,Ward.polar,polarization,ite_mul,ite_pow] using cosine_square hj q b

end Z8
end HH
