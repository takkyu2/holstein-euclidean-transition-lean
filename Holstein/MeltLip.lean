module

public import Holstein.MeltSlip

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}
variable {V' : Glow.Field d L}

omit [NeZero L] in
theorem mass_le (w : V' ∈ spanOn A) :
    ∑ i, |V' i| ≤ A.card * ‖V'‖ := by
  have p (i : Roads d L) : |V' i| ≤ ‖V'‖ := by
    have q := single_le_sum (f:=fun j => (V' j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
    have r : ∑ j, (V' j)^2 = ‖V'‖^2 := by simp [EuclideanSpace.norm_sq_eq]
    rw [r] at q
    nlinarith [sq_abs (V' i),norm_nonneg V',abs_nonneg (V' i)]
  rw [← sum_subset (subset_univ A) (f:=fun i => |V' i|)
    (fun i _ e => by rw [on_iff.mp w i e,abs_zero])]
  exact (sum_le_sum (s:=A) (fun i _ => p i)).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem Smooth.elastic (s : Smooth k M R) (h : Rule b τ) (p : Roads d L → Mode)
    (X V : Glow.Field d L) :
    |Wave.flaw (Arc.strength τ) (energy τ R p) (X+V) -
      Wave.flaw (Arc.strength τ) (energy τ R p) X| ≤ unit b * ∑ i, |V i| := by
  rw [split_slip,split_slip,add_sub_add_comm,← sum_sub_distrib]
  refine (abs_add_le ..).trans ((add_le_add (s.lip X V) ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun i _ => slip_lip h.pos (p i) ((X+V) i) (X i)))).trans ?_)
  simp only [PiLp.add_apply,add_sub_cancel_left,← mul_sum]
  simpa only [add_mul,one_mul] using
    mul_le_mul_of_nonneg_right h.slope (show 0 ≤ ∑ i, |V i| from sum_nonneg fun _ _ => abs_nonneg _)

theorem Smooth.lipschitz (s : Smooth k M R) (h : Rule b τ) (p : Roads d L → Mode)
    (A : Finset (Roads d L)) :
    Lip (spanOn A) (Wave.base (Arc.strength τ)) (energy τ R p) (unit b*A.card) := by
  intro X V t
  rw [mul_assoc]
  exact (s.elastic h p X V).trans (mul_le_mul_of_nonneg_left (mass_le t) (unit_pos _).le)

end Melt
end HH
