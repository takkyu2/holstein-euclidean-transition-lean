module

public import Holstein.HarmonicSites

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {N : ℕ} [NeZero N] {V : Type} [Fintype V] [DecidableEq V]

theorem character_trace (R : Trial ρ₀) [NeZero R.m] (s : 2*(R.m+1) < N)
    (u : ℝ) {n : V → ℤ} (z : ∀ v, n v ∈ modes 1) (A : COp (Space R V)) :
    (∑ x : V → Tri.Spin N, waveField n x *
      ((tray R u x : ℂ) * trace (Sew.pad R (style u ∘ x) * A))) =
      ∑ i, ∑ j, (exp (u * (numberQ i / R.m)) : ℂ) * ↑(packed R n i j) * A j i := by
  have g (x : V → Tri.Spin N) (i j : Space R V) :
      waveField n x * ((tray R u x : ℂ) * (pad R (style u ∘ x) i j * A j i)) =
        waveField n x * ((tray R u x : ℂ) * pad R (style u ∘ x) i j) * A j i := by ring
  simp only [trace,diag_apply,Matrix.mul_apply,Finset.mul_sum,g]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_mul,fourier R s u z]

theorem heat_sym {I : Type} [Fintype I] [DecidableEq I] (A : Op I) (s : ℝ) (i j : I) :
    kernel A s i j = kernel A s j i := by
  simp only [kernel,Heat.root,Heat.mix,of_apply]
  exact sum_congr rfl fun _ _ => mul_right_comm ..

theorem field_entry {d L : ℕ} [NeZero L] (R : Trial ρ₀) [NeZero R.m] (ht : 0 < R.t) (u : ℝ)
    (i j : Basis (Z8.Index d R.m L) R.K) :
    kernel (HH.ham R.K (Z8.wire d R.m L) R.t (Z8.field R.m R.t (atU R u))) R.time i j =
      exp (u/slope R.D*(total i/R.m))*kernel (refH R d L) R.time j i := by
  have e : HH.ham R.K (Z8.wire d R.m L) R.t (Z8.field R.m R.t (atU R u)) =
      refH R d L - increment R u • diagonal total := by
    rw [offset,refH,HH.ham,HH.ham,add_smul,sub_add_eq_sub_sub]
  rw [e,refH,kernel_field (ham_sym ..) (conserve _ _ _ _),diagonal_mul,chart R ht]
  exact congrArg (_ * ·) (heat_sym _ _ i j)

end Period
end HH
