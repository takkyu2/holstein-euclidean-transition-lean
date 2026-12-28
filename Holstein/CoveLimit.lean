module

public import Holstein.CoveGrid

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Cove

open scoped ENNReal
open Sea Period Wave Glow Globe Grove Rail
variable {d L b n m N : ℕ} [NeZero L] {x y z : Sites d L}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ p t : ℝ} {u v : Loop.Chain d L ℤ}
    {i j : Roads d L} {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}

theorem restricted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : List E}
    {A B : E → ℝ≥0∞} (x : E) (g : ∀ y ∈ Wave.space l, A (x+y) ≤ B (x+y)) :
    mean l A x ≤ mean l B x := by
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  induction l generalizing x with
  | nil => simpa only [circle,add_zero] using g 0 (Submodule.zero_mem _)
  | cons u l ih =>
    simp only [circle]
    refine lintegral_mono fun s => ih _ ?_
    intro y h
    rw [add_assoc]
    exact g _ (Wave.space_iff.mpr ⟨s,y,h,rfl⟩)

theorem mono_grad (D : Glow.Field d L)
    (q : ∀ f, O (D+grad f) ≤ P (D+grad f)) : mean (axes d L) O D ≤ mean (axes d L) P D := by
  apply restricted D
  rw [axes_space]
  rintro H ⟨f,t⟩
  rw [show H = grad f from by ext e;exact t e (mem_univ e)]
  exact q f

theorem mean_fin {ι : Type} (s : Finset ι)
    {g : ι → Glow.Field d L → ℝ≥0∞} (m : ∀ i, Measurable (g i)) (D : Glow.Field d L) :
    mean (axes d L) (fun y => ∑ i ∈ s, g i y) D = ∑ i ∈ s, mean (axes d L) (g i) D := by
  rw [mean,Melt.circle_fin _ _ m,mul_sum];rfl

end Cove
end HH
