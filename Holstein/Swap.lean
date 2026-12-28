module

public import Holstein.GrandCell

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


open Word
variable {X : Type} [Fintype X] [DecidableEq X]


def sw (X : Type) := Equiv.prodComm (GroupState X) (GroupState X)
theorem basis_sw (X : Type) [Fintype X] [DecidableEq X] :
    pull (sw X) (basis X) = basis X := by
  ext i j
  exact mul_comm (cartan X i.2 j.2) (cartan X i.1 j.1)

theorem exchange_sw (i j : Double X) : exchange X (sw X i) (sw X j) = exchange X j i :=
  mul_comm (up X i.2 j.2) (up X j.1 i.1)

theorem h_sw (X : Type) [Fintype X] [DecidableEq X] (h : ℝ) :
    pull (sw X) (pulled X h) = pulled X h := by
  rw [energy,netZ_diag,az,ten_diag]
  ext i j
  have a : totalZ (sw X i).1 * totalZ (sw X i).2 = totalZ i.1 * totalZ i.2 := mul_comm ..
  have b : totalZ (sw X i).1 + totalZ (sw X i).2 = totalZ i.1 + totalZ i.2 := add_comm ..
  simp only [pull_app,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    transpose_apply,exchange_sw,diagonal_apply,Matrix.one_apply,(sw X).injective.eq_iff,a,b]
  ring

theorem raw_sw (c h : ℝ) (i : Double X) : raw c h (sw X i) = raw c h i := by
  unfold raw rot
  rw [← pull_app (sw X) (basis X * _ * (basis X)ᵀ) i i,pull_mul,pull_mul,pull_T,basis_sw,pull_kernel _ (pulled_T ..),h_sw]

theorem sample_sw (c h : ℝ) (i : Double X) : sample c h (sw X i) = sample c h i := by
  rw [sample_ratio,sample_ratio,raw_sw]

theorem observe_sw (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) (g : Point → ℝ) :
    observe X c h (fun p => g p.swap) = observe X c h g := by
  rw [observe,observe,onGrid,onGrid,← Equiv.sum_comp (sw X)
    (fun i => sample c h i * g (point i))]
  exact sum_congr rfl fun i _ => by rw [sample_sw]; rfl

theorem observe_cont (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (c : ℝ) (g : Point → ℝ) : Continuous (fun h => observe X c h g) :=
  continuous_finsetSum _ (fun i _ => (sample_cont c i).mul continuous_const)

theorem observe_add (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) (g f : Point → ℝ) :
    observe X c h (fun p => g p + f p) = observe X c h g + observe X c h f := by
  simp only [observe,onGrid,mul_add,sum_add_distrib]

theorem observe_scale (X : Type) [Fintype X] [DecidableEq X] (c h a : ℝ) (g : Point → ℝ) :
    observe X c h (fun p => a * g p) = a * observe X c h g := by
  simp only [observe,onGrid,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end Macro
end HH
