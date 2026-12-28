module

public import Holstein.MaskOrder

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d m L K : ℕ} {w : ℝ}
open Color



theorem color_tensor (w : ℝ) (x : Basis (Z8.Index d m L) K)
    (g : Sites d L → Color → ℝ) :
    colorMean w (fun c => ∏ i, g i (c i)) x =
      ∏ i, margin w (readZ (number (Z8.blockCell x i))) (g i) := by
  unfold margin
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm

theorem one_color (w : ℝ) (x : Basis (Z8.Index d m L) K) (i : Sites d L) (f : Color → ℝ) :
    colorMean w (fun c => f (c i)) x =
      margin w (readZ (number (Z8.blockCell x i))) f := by
  classical
  let g (j : Sites d L) := if j=i then f else fun _ => (1:ℝ)
  have q (c : Sites d L → Color) : ∏ j, g j (c j) = f (c i) := by simp [g,ite_apply]
  have e := color_tensor w x g
  simp_rw [q] at e
  rw [e,prod_eq_single_of_mem i (mem_univ _)]
  · simp [g]
  exact fun j _ a => by simp only [g,ite_eq_right a,margin_one]

theorem two_colors (w : ℝ) (x : Basis (Z8.Index d m L) K) {i j : Sites d L}
    (h : i ≠ j) (f k : Color → ℝ) :
    colorMean w (fun c => f (c i)*k (c j)) x =
      margin w (readZ (number (Z8.blockCell x i))) f *
      margin w (readZ (number (Z8.blockCell x j))) k := by
  classical
  let g (p : Sites d L) (a : Color) := (if p=i then f a else 1)*(if p=j then k a else 1)
  have q (c : Sites d L → Color) : ∏ p, g p (c p) = f (c i)*k (c j) := by
    simp only [g,Finset.prod_mul_distrib]
    simp
  have e := color_tensor w x g
  simp_rw [q] at e
  rw [e,← mul_prod_erase _ _ (mem_univ i),prod_eq_single_of_mem j
    (mem_erase.mpr ⟨h.symm,mem_univ _⟩)]
  · simp [g,h,h.symm]
  intro p b c
  simp only [g,ite_eq_right (mem_erase.mp b).1,ite_eq_right c,one_mul,margin_one]

end Period
end HH
