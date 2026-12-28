module

public import Holstein.JoinGlued

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}


theorem flip_arm (a b : Layout V) (l : Bool) (x : V) (r γ : Bool) :
    twist (Sew.factor a b) (arm K a l x r γ) = arm K b l x r γ := by
  cases l <;> cases r <;> simp only [arm_in,arm_out,base_arm,adj_arm,twist_mul (fac_sq a b),
    twist_T,flip_mode,P,twist_diag (fac_sq a b)]

def diagPair {I J : Type} (p : I → ℝ) (q : J → ℝ) (x : I × J) := p x.1 * q x.2

theorem twist_box {I J : Type} (p : I → ℝ) (q : J → ℝ) (A : Op I) (B : Op J) :
    twist (diagPair p q) (tensor A B) = tensor (twist p A) (twist q B) := by
  ext i j
  simp only [twist_at,diagPair,tensor,of_apply];ring

theorem twist_id {I : Type} [DecidableEq I] {p : I → ℝ} (h : ∀ i, p i * p i = 1) :
    twist p (1 : Op I) = 1 := by
  rw [← diagonal_one,twist_diag h]

theorem apart_twist {I J : Type} [DecidableEq I] [DecidableEq J]
    {p : I → ℝ} {q : J → ℝ} (hp : ∀ i, p i * p i = 1) (hq : ∀ j, q j * q j = 1)
    (A : Op I) (B : Op J) :
    twist (diagPair p q) (apart A B) = apart (twist p A) (twist q B) := by
  rw [apart,apart,twist_add,twist_box,twist_box,twist_id hp,twist_id hq]

theorem diag_sq {I J : Type} {p : I → ℝ} {q : J → ℝ} (hp : ∀ i, p i * p i = 1)
    (hq : ∀ j, q j * q j = 1) (i : I × J) :
    diagPair p q i * diagPair p q i = 1 := by
  rw [diagPair,mul_mul_mul_comm,hp,hq,mul_one]

end Join
end HH
