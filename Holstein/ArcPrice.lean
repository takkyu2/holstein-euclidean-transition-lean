module

public import Holstein.NarrowArc
public import Holstein.ReturnUpper

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d b n L : ℕ} [NeZero L] [NeZero b] [NeZero n]
variable {E : Correction d (b*n) L} {u v r : ℝ}
variable (p : Meeting c H x y s)


theorem arc_point (a : Small c E) (h : v ∈ zone (32*c)) (m : d ≤ 3)
    (f : Tight b r) (r₀ : 0 ≤ r) (z : Z8.Box d L → Fin n) :
    v - 1 - 3*stiffness c s*r ≤ (ensemble p E v).siteReturn (arc b n ∘ z) := by
  let M := ensemble p E v
  let q := arc b n ∘ z
  have t : v-1 ≤ M.site q := by
    have w := (abs_le.mp (a.norm v h q)).1
    change v*signal .sc + E v q ≥ _
    simp only [signal,↓reduceIte,mul_one]
    linarith
  apply sub_le_sub t
  have j : 0 ≤ stiffness c s := by linarith [p.cpos,(local_costs p).1]
  refine (sum_le_sum (g:=fun _ => stiffness c s*r) ?_).trans ?_
  · intro i _
    change penalty c x y s (gap (q 0) (q i)) .sc .sc ≤ _
    rw [cos_penalty]
    refine mul_le_mul_of_nonneg_left (f _ ?_) j
    have w := arc_bounds b n (z 0)
    have w' := arc_bounds b n (z i)
    simp only [gap,q,Function.comp_apply]
    exact abs_le.mpr ⟨by linarith [w.1,w'.2],by linarith [w.2,w'.1]⟩
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  have g : (M.dirs.card:ℝ) ≤ 3 := by exact_mod_cast (M.axis_count rfl).trans m
  exact mul_le_mul_of_nonneg_right g (mul_nonneg j r₀)

theorem arc_energy (a : Small c E) (h : v ∈ zone (32*c)) (m : d ≤ 3)
    (f : Tight b r) (r₀ : 0 ≤ r) (z : Z8.Box d L → Fin n) :
    size (Z8.Box d L) * (v - 1 - 3*stiffness c s*r) ≤
      (ensemble p E v).energy univ (arc b n ∘ z) := by
  rw [full_energy,size,← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => arc_point p a h m f r₀ (shiftSite i z)

end Tri
end HH
