module

public import Holstein.ProjectedCorner

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat Macro

variable {d m : ℕ} [NeZero m] {c t k B lo hi μ : ℝ}

def leftField (m : ℕ) (c t k B : ℝ) := field m t (testField c k (-B) m)
def rightField (m : ℕ) (c t k B : ℝ) := field m t (testField c k B m)

theorem Window.opening (p : Window d m c t k B lo hi) (g : 0 < c) (w : 0 < B) :
    leftField m c t k B < rightField m c t k B ∧
    beta c m t * (rightField m c t k B - leftField m c t k B) = 2*B/m := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have a := scale_pos m p.1
  have l : beta c m t * (rightField m c t k B - leftField m c t k B) = 2*B/m := by
    unfold beta leftField rightField field testField
    field_simp
    ring
  have h : 0 < beta c m t * (rightField m c t k B - leftField m c t k B) := by
    rw [l];positivity
  exact ⟨sub_pos.mp (pos_of_mul_pos_right h (by linarith [p.2.1])),l⟩

theorem Window.threshold (p : Window d m c t k B lo hi) (g : 0 < c)
    (w : 0 < B) (n : ℕ) {u : ℝ} (h : u ∈ Set.Icc lo hi) :
    ∃! x, x ∈ Set.Ioo (leftField m c t k B) (rightField m c t k B) ∧
      rho d m t (beta c m t) x n = u := by
  have hb : 1 ≤ beta c m t := by linarith [p.2.1]
  have v := budget d m (show 3 ≤ n+3 by omega)
  have a : Continuous (meanCharge (wire d m (n+3)) t (beta c m t)) :=
    continuous_iff_continuousAt.mpr fun x => (density_deriv v hb t x).continuousAt
  obtain ⟨x,z,b⟩ := intermediate_value_Ioo (p.opening g w).1.le a.continuousOn
    (show u ∈ Set.Ioo _ _ from ⟨(p.left le_rfl n).trans_le h.1,h.2.trans_lt (p.right le_rfl n)⟩)
  exact ⟨x,⟨z,b⟩,fun y hy => (density_strict v hb t).injective (hy.2.trans b.symm)⟩

theorem Window.peak (p : Window d m c t k B lo hi) (g : 0 < c)
    (w : 0 < B) (n : ℕ) :
    ∃ x ∈ Set.Ioo (leftField m c t k B) (rightField m c t k B),
      hi-lo < 2*B/m *
        (vol (Index d m (n+3))*fluctuation (wire d m (n+3)) t (beta c m t) x) := by
  have hb : 1 ≤ beta c m t := by linarith [p.2.1]
  have v := budget d m (show 3 ≤ n+3 by omega)
  have a : Continuous (meanCharge (wire d m (n+3)) t (beta c m t)) :=
    continuous_iff_continuousAt.mpr fun x => (density_deriv v hb t x).continuousAt
  obtain ⟨l,h⟩ := p.opening g w
  obtain ⟨x,z,b⟩ := exists_hasDerivAt_eq_slope _ _ l a.continuousOn
    (fun y _ => density_deriv v hb t y)
  rw [eq_div_iff (sub_pos.mpr l).ne'] at b
  refine ⟨x,z,?_⟩
  rw [← h]
  have u := sub_lt_sub (p.right le_rfl n) (p.left le_rfl n)
  unfold rho at u
  unfold rightField leftField at *
  linarith only [u,b]

end Z8
end HH
