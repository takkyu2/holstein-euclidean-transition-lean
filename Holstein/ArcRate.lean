module

public import Holstein.WaveCollect

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem slope (d : ∀ x, HasDerivAt f (g x) x) (r : x < y) :
    ∃ z ∈ Set.Ioo x y, f y - f x = g z * (y-x) := by
  obtain ⟨z,t,e⟩ := exists_hasDerivAt_eq_slope f g r
    (continuous_iff_continuousAt.mpr fun x => (d x).continuousAt).continuousOn (fun z _ => d z)
  exact ⟨z,t,((eq_div_iff (sub_pos.mpr r).ne').mp e).symm⟩

theorem from_rate (d : ∀ x, HasDerivAt f (g x) x) (m : ∀ x, |g x| ≤ a) (x y) :
    |f y - f x| ≤ a*|y-x| := by
  have w := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=g) (fun i _ => (d i).hasDerivWithinAt) (C:=a)
    (fun i _ => by rw [Real.norm_eq_abs];apply m) (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs] using w

theorem from_two_rates (d : ∀ x, HasDerivAt f (g x) x)
    (e : ∀ x, HasDerivAt g (h x) x) (m : ∀ x, |h x| ≤ a) (x v) :
    |f (x+v)+f (x-v)-2*f x| ≤ 2*a*v^2 := by
  have t (z : ℝ) : HasDerivAt (fun w => f (w+v)-f w) (g (z+v)-g z) z :=
    ((d (z+v)).comp_add_const z v).sub (d z)
  have r (z : ℝ) : |g (z+v)-g z| ≤ a*|v| := by
    simpa using from_rate e m z (z+v)
  have l := from_rate t r (x-v) x
  rw [sub_add_cancel,sub_sub_cancel,show f (x+v)-f x-(f x-f (x-v)) =
    f (x+v)+f (x-v)-2*f x by ring,mul_assoc,← sq,sq_abs] at l
  exact l.trans (by linarith only [show 0 ≤ a*v^2 from mul_nonneg ((abs_nonneg _).trans (m 0)) (sq_nonneg _)])

end Arc
end HH
