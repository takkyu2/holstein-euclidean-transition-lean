module

public import Holstein.JoinModes

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}


variable (a : Layout V) (x : V) (γ : Bool)

theorem complement (K : ℕ) :
    trail K (a.front x) * P V K =
      Bundle.slot x (Transition.parity K) * trail K (outer a true x) := by
  change trail K (a.front x) * trail K (fun _ => true) = _
  have f : Sew.mix (a.front x) (fun _ => true) x = true := by simp [Sew.mix,a.self]
  rw [trail_mul,trail_out K x f]
  congr 2
  funext y
  by_cases n : y=x
  · simp [n,skip,outer,a.self]
  simp [skip,n,Sew.mix,outer,split_order a (Ne.symm n)]

theorem arm_in (K : ℕ) :
    arm K a true x false γ = (mode K a x γ)ᵀ * P V K := by
  rw [mode,line_T _ (a.self x),line_eq,Matrix.mul_assoc,complement,← Matrix.mul_assoc,← slot_mul]
  rfl

theorem arm_T (K : ℕ) (h r : Bool) :
    (arm K a h x r γ)ᵀ = arm K a h x (!r) γ := by
  have q : outer a h x x = false := by simp [outer,a.self]
  rw [arm,line_T _ q]
  cases r <;> simp [arm,legAt]

theorem arm_out (K : ℕ) :
    arm K a true x true γ = P V K * mode K a x γ := by
  have d : (P V K)ᵀ = P V K := diagonal_transpose _
  rw [← Bool.not_false,← arm_T,Bool.not_false,arm_in,transpose_mul,transpose_transpose,d]

theorem base_arm (K : ℕ) : arm K a false x false γ = mode K a x γ := rfl

theorem adj_arm (K : ℕ) : arm K a false x true γ = (mode K a x γ)ᵀ := by
  rw [← base_arm,arm_T];rfl

end Join
end HH
