module

public import Holstein.LoopEnergy
public import Holstein.LoopBox

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {u v : Chain d L ℤ} {p : Sites d L → ℤ} {q : Tile d L ℤ}
variable {F : Glow.Field d L} {B : ℝ}

def fee (d r : ℕ) (B : ℝ) :=
  √(((2*(r:ℝ)+1)^d)*d) * (((2*r+2)^d*((2*r+1)*B))*(2*π))

omit [NeZero L] in
theorem field_dom (F : Glow.Field d L) (A : Finset (Roads d L))
    (h : ∀ e, e ∉ A → F e = 0) (f : ∀ e, |F e| ≤ B) (p : 0 ≤ B) :
    ‖F‖ ≤ √(A.card:ℝ)*B := by
  have e : ‖F‖^2 = ∑ i ∈ A, F i^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    exact (sum_subset (subset_univ A) fun i _ j => by rw [h i j];simp).symm
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [e,mul_pow,sq_sqrt (by positivity)]
  refine (sum_le_sum (s:=A) (fun i _ => show F i^2 ≤ B^2 by
    rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (f i) _)).trans ?_
  rw [sum_const,nsmul_eq_mul]

theorem piece_norm (w : Closed q) (s : wraps z r q) (b : 2*r+1 < L) :
    ‖lift (piece z r q)‖ ≤ fee d r (bulk q) := by
  refine (field_dom _ (Glow.box z r) ?_ (B:=(((2*(r:ℝ)+2)^d*((2*r+1)*bulk q))*(2*π)))
    ?_ (by positivity)).trans ?_
  · rintro ⟨x,i⟩ e
    have h : r < sep x z := lt_of_not_ge fun t => e (mem_filter.mpr ⟨mem_univ _,t⟩)
    rw [lift_val,piece_support w s b _ h];simp
  · rintro ⟨x,i⟩
    rw [lift_val,abs_mul,abs_of_pos (by positivity : 0<2*π)]
    exact mul_le_mul_of_nonneg_right (piece_cost w s b i x) (by positivity)
  unfold fee
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast box_card z r))
    (by positivity)

end Loop
end HH
