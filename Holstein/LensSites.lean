module

public import Holstein.LensDistance
public import Holstein.UnionOrder

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
open Z8 Wall.Model
variable {d N L m : ℕ} [NeZero L] [NeZero m] {ρ₀ : Option Bool} {a : Bool}
    {c t β μ k u v : ℝ} {D : Junction}
    {M : Op (Site (Index d m L))}

def Floor (d m : ℕ) [NeZero m] (c t k : ℝ) (f : ℕ → ℝ) :=
  ∀ᶠ r : ℕ in atTop, ∀ᶠ n in atTop, ∀ M,
    ResolvesPair d m (phaseIndex n+3) t (beta c m t) (field m t k) M →
      ∀ i j, r ≤ sep i j → ∀ x y, f (sep i j) ≤ M (leg i x) (leg j y)

theorem transfer (b : 1 ≤ beta c m t) (q : Tracked d m true c t k)
    {f : ℕ → ℝ}
    (z : ∀ᶠ r : ℕ in atTop, pref m t * exp (-(r:ℝ)/4) ≤ f r)
    (s : ∀ᶠ n in atTop, ∀ i j : Z8.Box d (phaseIndex n+3), 10000 ≤ sep i j →
      2 * f (sep i j) ≤ pairing m t (beta c m t) (field m t k) i j) :
    Floor d m c t k f := by
  obtain ⟨r,h⟩ := eventually_atTop.1 z
  unfold Floor
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop 10000] with R g l
  filter_upwards [q,s] with n w u M a i j e x y
  have y₀ := l.trans e
  have v : i ≠ j := by
    rintro rfl
    rw [sep_self] at y₀
    omega
  have p := close_to_cell (phase_shape n).1 b a (w _ a i j v) x y
  linarith only [u i j y₀,p,h _ (g.trans e)]

theorem three (b : 1 ≤ beta c m t) (q : Tracked 3 m true c t k) (w : Keel.LongPair m c t k) :
    Floor 3 m c t k (fun _ => Keel.pairFloor / 2) := by
  refine transfer b q ?_ ?_
  · filter_upwards [fall_behind (pref m t) (half_pos Keel.pairFloor_pos)] with r e
    exact e.trans (mul_le_of_le_one_right (half_pos Keel.pairFloor_pos).le (Drum.depth_small _))
  filter_upwards [w] with n h i j s
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply h
  rintro rfl
  rw [sep_self] at s
  omega

theorem two (b : 1 ≤ beta c m t) (q : Tracked 2 m true c t k)
    (w : PowerLaw m t (beta c m t) (field m t k)) :
    Floor 2 m c t k (fun r => baseline/2 * Drum.depth r) := by
  refine transfer b q (fall_behind _ (half_pos baseline_pos)) ?_
  filter_upwards [w.2.2] with n h i j s
  exact le_trans (le_of_eq (by ring)) (h i j s).1

end Lens
end HH
