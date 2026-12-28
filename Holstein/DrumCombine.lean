module

public import Holstein.DrumSample

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Wave
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {l j o : List E} {x y u v w : E} {a b c r s t k m R : ℝ}
    {U V W f g : E → ℝ} {P Q : E → ℝ≥0∞} {I J H : Submodule ℝ E}

variable {h : E → ℂ}

theorem tight_of (p : Ready l U) (u : Twin U U) (b : Cap h r) (d : Mirror h)
    (i : 0 ≤ a) (s : RMS (law l U 0) (fun y => h y-a) (9/100*a)) :
    ∃ m, a/2 ≤ m ∧ Tight l U h m := by
  have := p.prob 0
  have w := s.mean_cost (b.int p 0)
  have z := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans w)
  change -(avg l U h 0-a).re ≤ _ at z
  rw [Complex.sub_re,Complex.ofReal_re] at z
  have j := d.real b.cont p u
  refine ⟨(avg l U h 0).re,by linarith,by linarith,j.symm,?_⟩
  rw [j]
  exact s.center.mono (by linarith)


variable {ι : Type} [Fintype ι] [Nonempty ι] {T : ι → E → ℂ}

theorem combine (p : Ready l U) (u : Twin U U) (b : ∀ i, Cap (T i) 1)
    (d : ∀ i, Mirror (T i)) (i : 0 ≤ t) (v : t ≤ 1) (B : Finset ι)
    (g : 200*(B.card:ℝ) ≤ t*Fintype.card ι)
    (q : ∀ j ∉ B, ∃ a : ℝ, t ≤ a ∧
      RMS (law l U 0) (fun y => T j y-a) (8/100*a)) :
    ∃ m, t/2 ≤ m ∧ Tight l U (sample T) m := by
  classical
  have t₁ (j) : ∃ a : ℝ, t ≤ a ∧ RMS (law l U 0) (fun y => T j y-a)
      (8/100*a + if j ∈ B then 2 else 0) := by
    by_cases n : j ∈ B
    · rw [ite_eq_left n]
      refine ⟨t,le_rfl,((b j).minus t |>.trivial p 0).mono ?_⟩
      rw [Complex.norm_real,Real.norm_of_nonneg i];linarith
    rw [ite_eq_right n]
    simp only [add_zero]
    exact q j n
  choose A y H using t₁
  let N : ℝ := Fintype.card ι
  have n : 0 < N := by unfold N;positivity
  have k : t*N ≤ ∑ j, A j := by
    have e := sum_le_sum (s:=univ) (fun j _ => y j)
    rwa [sum_const,card_univ,nsmul_eq_mul,mul_comm] at e
  have e : t ≤ N⁻¹*(∑ j, A j) := by
    rw [le_inv_mul_iff₀ n,mul_comm];exact k
  have c := sample_rms (T:=T) (m:=A) (b:=fun j =>
    8/100*A j + if j ∈ B then 2 else 0) H
  have a : (∑ j, (8/100*A j + if j ∈ B then 2 else 0)) ≤ 9/100 * ∑ j, A j := by
    rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul]
    linarith only [g.trans k]
  obtain ⟨w,h,j⟩ := tight_of p u (sample_cap b) (sample_mirror d) (i.trans e)
    (c.mono ((mul_le_mul_of_nonneg_left a (inv_nonneg.mpr n.le)).trans_eq (by ring)))
  exact ⟨w,(div_le_div_of_nonneg_right e (by norm_num : (0:ℝ) ≤ 2)).trans h,j⟩

end Drum
end HH
