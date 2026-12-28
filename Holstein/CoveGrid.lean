module

public import Holstein.CoveGrad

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

theorem sample {ι : Type} [Fintype ι] (a : ι → Sites d L → ℝ) (m : Measurable O)
    (p : periodic O) (D : Glow.Field d L) (c : ℝ≥0∞)
    (u : ∀ f : Sites d L → ℝ, ∑ i, O (D+grad (f+a i)) = c) :
    (Fintype.card ι:ℝ≥0∞) * mean (axes d L) O D = c := by
  let S := fun i x => O (x+grad (a i))
  have v (i) : Measurable (S i) := m.comp (show Continuous (fun x => x+grad (a i)) by fun_prop).measurable
  have h (i) : mean (axes d L) (S i) D = mean (axes d L) O D :=
    (Cove.shift _ O D _).symm.trans (slide_grad m p D _)
  have r (f : Sites d L → ℝ) : ∑ i, S i (D+grad f) = c := by
    rw [← u f]
    refine sum_congr rfl fun i _ => congrArg O ?_
    ext e
    simp only [PiLp.add_apply,grad_eval,Pi.add_apply];ring
  have y := same_grad (O:=fun z => ∑ i, S i z) (P:=fun _ => c) D r
  rwa [mean_sum _ v,mean_const,show (∑ i, mean (axes d L) (S i) D) =
      (Fintype.card ι:ℝ≥0∞) * mean (axes d L) O D by simp [h]] at y

end Cove
end HH
