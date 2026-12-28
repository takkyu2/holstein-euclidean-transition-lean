module

public import Holstein.Pulse
public import Holstein.WardDefect

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z a b : ℝ}
variable {D : Junction}
open Period Product
variable {L : ℕ} [NeZero L]


def intensity (F : Roads d L → ℝ) := ∑ j, F j ^ 2

def transverse (F : Roads d L → ℝ) :=
  ∀ p : Sites d L → ℝ, ∑ j, Ward.diff p j * F j = 0

def ratio (m : ℕ) [NeZero m] (c t k : ℝ) (F : Roads d L → ℝ) :=
  pulse m c t k F / intensity F

def straight (L : ℕ) (a : Fin d) (j : Roads d L) := if j.2 = a then (1:ℝ) else 0

def cycle (d m L : ℕ) [NeZero L] [NeZero m] (c t k : ℝ) (a : Fin d) :=
  ((L:ℝ)^2/(L:ℝ)^d) * pulse m c t k ((L:ℝ)⁻¹ • straight L a)

omit [NeZero L] in
theorem straight_norm (a : Fin d) : intensity (straight L a) = (L:ℝ)^d := by
  rw [intensity,Fintype.sum_prod_type]
  simp [straight,Sites,Box]

omit [NeZero L] in
theorem straight_flat (a : Fin d) : Ward.Flat (straight L a) 0 := by
  refine ⟨le_rfl,fun e => ?_,fun x y i => ?_⟩
  · unfold straight;split <;> norm_num
  simp [straight]

theorem straight_transverse (a : Fin d) : transverse (straight L a) := by
  intro p
  rw [Fintype.sum_prod_type]
  simp only [Ward.diff,streets,straight,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_univ,ite_true,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Fintype.sum_equiv (Equiv.addRight (Period.shift a : Sites d L)).symm
    p _ (fun i => by simp))

end Z8
end HH
