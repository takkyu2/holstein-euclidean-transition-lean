module

public import Holstein.SheetRead

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d m L K : ℕ} {w : ℝ} {ρ₀ : Option Bool}


def mean (ρ₀ : Option Bool) (w : ℝ) (p : Cell.Spin) (f : Color → ℝ) :=
  ∑ a, portionZ ρ₀ w a p * f a

theorem mean_one (z : Cell.Spin) : mean ρ₀ w z (fun _ => 1) = 1 := by
  cases ρ₀
  · exact margin_one _
  simp [mean,three,portionZ,Period.bill,partMask]
  ring

theorem mean_ink (z : Cell.Spin) : mean ρ₀ w z ink = sectionZ w z := by
  cases ρ₀
  · exact ink_moment _
  simp [mean,three,portionZ,Period.bill,partMask,ink]
  ring

theorem average (t : 3/4 ≤ w) [NeZero m] (x : Basis (Z8.Index d m L) K)
    {i j : Sites d L} (e : i ≠ j) :
    w^2 * blend ρ₀ w (fun c => ink (c i)*ink (c j)) x = Z8.chargeProduct m K i j x := by
  classical
  let g (p : Sites d L) (a : Color) := (if p=i then ink a else 1)*(if p=j then ink a else 1)
  have q (c : Sites d L → Color) : ∏ p, g p (c p) = ink (c i)*ink (c j) := by
    simp only [g,Finset.prod_mul_distrib]
    simp
  have r : blend ρ₀ w (fun c => ink (c i)*ink (c j)) x =
      ∏ i, mean ρ₀ w (readZ (number (Z8.blockCell x i))) (g i) := by
    unfold mean
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [prod_mul_distrib,q c]
    rfl
  rw [r,← mul_prod_erase _ _ (mem_univ i),prod_eq_single_of_mem j
    (mem_erase.mpr ⟨e.symm,mem_univ _⟩)]
  · have b : g i = ink := by funext a;simp [g,e]
    have l : g j = ink := by funext a;simp [g,e.symm]
    rw [b,l,mean_ink,mean_ink,sq,mul_mul_mul_comm,read_ink t,read_ink t]
    rfl
  intro p b c
  simp only [g,ite_eq_right (mem_erase.mp b).1,ite_eq_right c,one_mul,mean_one]

end Sheet
end HH
