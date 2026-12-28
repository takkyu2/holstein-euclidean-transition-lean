module

public import Holstein.ArcLock

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem coerce (v t : ℝ) :
    63/64*α*v^2 ≤ 100*t^2+α*(v-t)^2 := by
  unfold α
  linarith only [sq_nonneg (v-64*t),sq_nonneg t]

theorem pit_below (ht : 0 < τ) (x v : ℝ) (n : ℕ) :
    63/64*strength τ*v^2 ≤ free (pit τ (x+v) n)+free (pit τ (x-v) n)-2*free (pit τ x n) := by
  refine below (pit_valid ht _ _) (pit_valid ht _ _) (pit_valid ht _ _) (fun a b => ?_)
  have w := mul_le_mul_of_nonneg_left (coerce v ((a-b)/2)) (sq_nonneg τ)
  have t := mul_le_mul_of_nonneg_left (lock_bowl n a b) (sq_nonneg τ)
  unfold pit strength
  linarith only [w,t]

theorem pit_above (ht : 0 < τ) (x v : ℝ) (n : ℕ) :
    free (pit τ (x+v) n)+free (pit τ (x-v) n)-2*free (pit τ x n) ≤ strength τ*v^2 := by
  refine above (pit_valid ht _ _) (pit_valid ht _ _) (pit_valid ht _ _) (fun a => ?_)
  unfold pit
  exact le_of_eq (by ring)

def inside := Set.Icc (-radius) radius
def core (τ x : ℝ) := ∫ y in inside, fibre τ x y
def centre (τ x : ℝ) := -log (core τ x)

theorem fibre_pos (τ x y : ℝ) : 0 < fibre τ x y := mul_pos (exp_pos _) (exp_pos _)
theorem fibre_cont (τ x : ℝ) : Continuous (fibre τ x) := by
  have := G_cont;unfold fibre heat;fun_prop

end Arc
end HH
