module

public import Holstein.PhysicalCenter

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro
def window (D : Junction) (m : ℕ) := Wall.Model.rangeField (32*D.c) / 2 /
  (D.c * size (Fin m) * Period.slope D)

theorem narrow (D : Junction) : Tendsto (window D) atTop (𝓝 0) := by
  have y := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop
    (Wall.Model.rangeField (32*D.c)/2/(D.c * Period.slope D))
  refine y.congr' (Eventually.of_forall fun m => ?_)
  simp only [window,size,Fintype.card_fin,div_div]
  congr 1;ring

theorem field_near (D : Junction) {η : ℝ} (e : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ u ∈ Wall.Model.middle (32*D.c),
      let k := tunedField (Fin m) D.c (D.h m) (Period.slope D) u
      k ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32) ∧ |k-D.H| < η := by
  have l := D.center.1.sub (narrow D)
  have r := D.center.1.add (narrow D)
  rw [sub_zero] at l
  rw [add_zero] at r
  filter_upwards [eventually_gt_atTop 0,l.eventually_const_lt D.meet.shift.1,
    r.eventually_lt_const D.meet.field.2,
    l.eventually_const_lt (sub_lt_self D.H e),r.eventually_lt_const (lt_add_of_pos_right D.H e)]
    with m p a b i j u h
  have z : 0 < D.c * size (Fin m) * Period.slope D :=
    mul_pos (mul_pos D.meet.cpos (by simpa [size] using p)) D.meet.jump_pos
  have y : |u / (D.c * size (Fin m) * Period.slope D)| ≤ window D m := by
    rw [abs_div,abs_of_pos z]
    exact div_le_div_of_nonneg_right (abs_le.mpr h) z.le
  dsimp only [tunedField]
  obtain ⟨g,f⟩ := abs_le.mp y
  exact ⟨⟨by linarith only [g,a],by linarith only [b,f]⟩,
    abs_lt.mpr ⟨by linarith only [i,g],by linarith only [j,f]⟩⟩

end Z8
end HH
