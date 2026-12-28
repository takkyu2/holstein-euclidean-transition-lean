module

public import Holstein.SpreadBlock

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {n m s : ℕ} {A B : ℝ} {f g h : Sites d L → ℝ} {F G : Glow.Field d L}

def pour (i : Fin d) (f : Sites d L → ℝ) : Glow.Field d L :=
  Glow.vec fun e => if e.2 = i then f e.1 else 0

theorem pour_div (i : Fin d) (f : Sites d L → ℝ) (x) :
    Glow.div (pour i f) x = f x-f (x-Period.shift i) := by
  simp [Glow.div,pour,Glow.vec_eval,sum_sub_distrib]

omit [NeZero L] in
theorem pour_norm (i : Fin d) (f : Sites d L → ℝ) :
    ‖pour i f‖^2 = ∑ x, f x ^ 2 := by
  rw [Glow.field_norm,sum_eq_single i]
  · simp [pour,Glow.vec_eval]
  · intro j _ t;simp [pour,Glow.vec_eval,t]
  simp

def toll (d m : ℕ) := √(((m:ℝ)^d)⁻¹)

theorem pool_move (x : Sites d L) (v : Sites d L) (y : Sites d L) :
    pool m (x+v) y = pool m x (y-v) := by
  simp only [pool,on_block,Window,Loop.pos,Pi.add_apply,Pi.sub_apply]
  have h (i) : y i-(x i+v i) = y i-v i-x i := by abel
  simp only [h]

theorem advance (p : 0 < m) (i : Fin d) (e : sep x z + m ≤ r) :
    Move z r (pool m x) (pool m (x+Period.shift i)) (toll d m) := by
  refine ⟨pour i (pool m x),?_,fun y j w => ?_,fun y => ?_⟩
  · rw [toll,← Real.sqrt_sq (norm_nonneg _),pour_norm]
    exact Real.sqrt_le_sqrt (pool_sq p x)
  · have t : y ∉ block m x := fun u => w.not_ge ((triangle y x z).trans
      ((Nat.add_le_add_right (block_near u) _).trans (by omega)))
    simp [pour,Glow.vec_eval,pool,t]
  rw [pour_div,pool_move x]

end Spread
end HH
