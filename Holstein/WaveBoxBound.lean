module

public import Holstein.WaveRectangle

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}

def narrow (I : Submodule ℝ E) (r : ℝ) (U : E → ℝ) :=
  ∀ v ∈ I, ∀ x, |chord U x v| ≤ r*‖v‖^2

theorem square_small (m : 0 ≤ k) (h : narrow I k U) (p : v ∈ I) (q : w ∈ I)
    (x : E) : |rect U x v w| ≤ k/2*(‖v‖+‖w‖)^2 := by
  rw [four]
  have j (y : E) (u : y ∈ I) (b : ‖y‖ ≤ ‖v‖+‖w‖) :
      |chord U (x+half (v+w)) (half y)| ≤ k/4*(‖v‖+‖w‖)^2 := by
    refine (h _ (I.smul_mem _ u) _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2) m]
  have f := j (v+w) (I.add_mem p q) (norm_add_le _ _)
  have g := j (v-w) (I.sub_mem p q) (norm_sub_le _ _)
  exact (abs_sub ..).trans (by linarith only [f,g])

def trial (U : E → ℝ) (I : Submodule ℝ E) (k s t m : ℝ) :=
  ∃ x v w, v ∈ I ∧ w ∈ I ∧ s = ‖v‖ ∧ t = ‖w‖ ∧ m = |rect U x v w| / (k/2)

theorem rect_balance (y : 0 < k) (h : narrow I k U) : Balance (trial U I k) := by
  constructor
  · rintro _ _ _ ⟨x,v,w,p,q,rfl,rfl,rfl⟩
    exact ⟨x,w,v,q,p,rfl,rfl,by rw [rect_sym]⟩
  · rintro _ _ _ ⟨x,v,w,p,q,rfl,rfl,rfl⟩
    have e : ‖v‖ / 2 = ‖half v‖ := by
      rw [half,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)];ring
    have j : half v ∈ I := I.smul_mem _ p
    refine ⟨_,_,⟨x,half v,w,j,q,e,rfl,rfl⟩,⟨x+half v,half v,w,j,q,e,rfl,rfl⟩,?_⟩
    have t := rect_split U x (half v) (half v) w
    rw [twice] at t
    rw [t,← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le ..) (by positivity)
  rintro _ _ _ ⟨x,v,w,p,q,rfl,rfl,rfl⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact square_small y.le h p q x

theorem narrow.rect_le (h : narrow I k U) (y : 0 < k) (p : v ∈ I) (q : w ∈ I)
    (x : E) : |rect U x v w| ≤ 3*k*‖v‖*‖w‖ := by
  have a := (rect_balance y h).price (norm_nonneg v) (norm_nonneg w)
    (m:=|rect U x v w|/(k/2)) ⟨x,v,w,p,q,rfl,rfl,rfl⟩
  rw [div_le_iff₀ (by positivity)] at a
  linarith only [a,show 0 ≤ k*‖v‖*‖w‖ by positivity]

end Wave
end HH
