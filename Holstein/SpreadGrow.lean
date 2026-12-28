module

public import Holstein.SpreadWalk
public import Holstein.SpreadSum
public import Holstein.SpreadSplit

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {n m s : ℕ} {A B : ℝ} {f g h : Sites d L → ℝ} {F G : Glow.Field d L}

theorem pool_twice (w : 2*m ≤ L) (z : Sites d L) :
    pool (2*m) z = (Fintype.card (Fin d → Bool) : ℝ)⁻¹ •
      ∑ c, pool m (node z m c) := by
  funext x
  rw [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,sum_eq_single (code m z x)]
  · simp only [pool,below_node w,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
      Nat.cast_mul,Nat.cast_ofNat,mul_pow,and_true]
    split <;> simp [mul_comm]
  · intro c _ t;simp [pool,below_node w,t]
  simp

theorem grow (p : 0 < m) (w : 2*m ≤ L) (z : Sites d L) :
    Move z (2*m) (pool m z) (pool (2*m) z) (d*(m*toll d m)) := by
  rw [pool_twice w z]
  exact mean fun c => (walk p (node_near w z c)).pad (by omega) le_rfl

def point (z : Sites d L) := fun x => if x=z then (1:ℝ) else 0

theorem pool_one (z : Sites d L) : pool 1 z = point z := by
  funext x
  have h : x ∈ block 1 z ↔ x = z := by
    rw [on_block]
    refine ⟨fun t => ?_,fun h i => by simp [Loop.pos,h]⟩
    exact apart (Nat.eq_zero_of_le_zero (front_near (n:=0) fun i => Nat.le_of_lt_succ (t i)))
  simp [pool,h,point]

def fee (d n : ℕ) := ∑ j ∈ range n, (d:ℝ)*((↑(2^j:ℕ):ℝ)*toll d (2^j))

theorem diffuse (w : 2^n ≤ L) (z : Sites d L) :
    Move z (2^n) (point z) (pool (2^n) z) (fee d n) := by
  induction n with
  | zero =>
    rw [pow_zero,pool_one,fee,sum_range_zero]
    exact stationary ..
  | succ n ih =>
    rw [pow_succ'] at w ⊢
    have i := ih (by omega)
    rw [fee,sum_range_succ]
    exact (i.pad (by omega) le_rfl).trans (grow (by positivity) w z)

end Spread
end HH
