module

public import Holstein.ArcStrong
public import Holstein.ArcExact
public import Holstein.ArcSymmetry

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def lock (n : ℕ) (x : ℝ) := G x + (408+n)*wall x
def pit (τ x : ℝ) (n : ℕ) (y : ℝ) :=
  τ^2*lock n y + strength τ/2*(x-y)^2

theorem lock_bowl (n : ℕ) : Bowl 100 (lock n) := by
  intro x y
  have p := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (wall_low x y)
  unfold lock
  rcases le_total (max |x| |y|) (3*radius) with h|h
  · linarith only [p,wall_low x y,G_pair x y 100 fun _ t => bend_strong (t.trans h)]
  linarith only [p,wall_slope h,G_pair x y (-2) fun _ _ => bend_le _]

theorem strength_pos (ht : 0 < τ) : 0 < strength τ := mul_pos (pow_pos ht _) alpha

theorem pit_bowl (τ x : ℝ) (n : ℕ) : Bowl (100*τ^2) (pit τ x n) := by
  intro a b
  have t := mul_le_mul_of_nonneg_left (lock_bowl n a b) (sq_nonneg τ)
  have w := mul_nonneg (mul_nonneg (sq_nonneg τ) alpha.le) (sq_nonneg ((a-b)/2))
  unfold pit strength;linarith only [t,w]

theorem pit_valid (ht : 0 < τ) (x : ℝ) (n : ℕ) : Valid (pit τ x n) := by
  apply valid (by positivity : 0 < 100*τ^2) _ (pit_bowl τ x n)
  have := G_cont
  unfold pit lock wall rise
  fun_prop

end Arc
end HH
