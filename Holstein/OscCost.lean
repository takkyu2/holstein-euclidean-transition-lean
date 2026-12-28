module

public import Holstein.ChargeLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}

omit [Nonempty X] in
theorem floorZ (a : Budget w D) (s : Resolves (ham K w t μ) U)
    (b : 0 ≤ β) :
    exp (-β*allowance X D t μ) ≤ Z (ham K w t μ) U β :=
  (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (abs_le.mp (bottom_range a K t μ)).2
    (neg_nonpos.mpr b))).trans (bottom_Z (ham_sym ..) s β)

theorem heat_cost (a : Budget w D) (s : Resolves (ham K w t μ) U)
    (b : 2 ≤ β) :
    Heat.average (ham K w t μ) U β (fun i => cost (U i)) ≤
      4*allowance X D t μ + (16/β)*vol X := by
  let A := ham K w t μ
  let C := allowance X D t μ
  have n : 0 ≤ C := (control a K t μ).1
  have h : Aᵀ = A := ham_sym ..
  have p := Flow.variational h s β 1 (diagonal (energy : Basis X K → ℝ)) (diagonal_transpose _)
  have q : logZ (diagonal (energy : Basis X K → ℝ)) 1 ≤ 8*vol X := by
    let B := diagonal (energy : Basis X K → ℝ)
    have l := Z_bound a (complete (show Bᵀ = B from diagonal_transpose _)).1 0 0 le_rfl
    have v : Heat.Z B (frame B) 1 ≤ exp (8*vol X) := by simpa [ham,allowance,B] using l
    simpa only [B,logZ,Real.log_exp] using log_le_log (Z_pos ..) v
  have e : -β*C ≤ logZ A β := by
    rw [value h s,← Real.exp_le_exp,exp_log (Z_pos ..)]
    exact floorZ a s (by linarith)
  have k : Heat.average A U β (fun i => cost (U i)-β*ev (U i) A) ≤
      Heat.average A U β (fun i => cost (U i)-β*cost (U i)+β*C) := by
    apply av_le
    intro i
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp
      (atom_control a (s.1.mass_eq i) t μ)).2 (show 0 ≤ β by linarith)]
  simp only [one_mul] at p
  change _ ≤ Heat.average A U β (fun i => cost (U i)-β*ev (U i) A) at p
  have v := p.trans k
  rw [av_add,av_const,av_sub,av_scale] at v
  have x : 0 ≤ vol X := (vol_pos X).le
  have z : 0 < β := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < β-1 by linarith)
  rw [mul_add (β-1),← mul_assoc _ (16/β)]
  change _ ≤ _ * (4*C) + _
  have i : (8:ℝ) ≤ (β-1)*(16/β) := by
    rw [← mul_div_assoc,le_div_iff₀ z];linarith
  have j := mul_le_mul_of_nonneg_right i x
  linarith only [v,e,q,j,mul_le_mul_of_nonneg_right b n]

end Osc
end HH
