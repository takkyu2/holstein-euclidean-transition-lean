module

public import Holstein.WideWeak
public import Holstein.WardSecond

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z a b : ℝ}
variable {D : Junction}
open Period Product

def PolarBound (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ (P : Fin d → ℝ) (f : Sites d (phaseIndex n+3) → ℝ) (r : ℝ),
    (∀ a, |P a| ≤ 1) → Ward.Profile f r →
      |pulse m c t k (Ward.polar P f)| ≤ A * (4*r^2+Ward.toll (phaseIndex n+3)) *
        (↑(phaseIndex n+3:ℕ):ℝ)^d

theorem Crossing.polarized (w : Crossing d m t D u)
    (y : v < u) (g : v ∈ zone (32*D.c)) : PolarBound d m D.c t (tuned D m v) := by
  have b : 0 < beta D.c m t := lt_of_lt_of_le zero_lt_one w.cold
  refine ⟨Ward.amp d (Ward.peak D) / beta D.c m t,?_,?_⟩
  · unfold Ward.amp Ward.capacity
    have := Ward.peak_nn D
    positivity
  filter_upwards [w.needle y.ne g (N:=2*m+1) (by omega)] with n p P F l c₀ f
  obtain ⟨h,e⟩ := phase_shape n
  refine le_of_tendsto (pulse_limit D h b v (Ward.polar P F)).abs ?_
  filter_upwards [p.2] with K q
  obtain ⟨⟨ε,z⟩,i,_,a⟩ := q
  let S : Run := ⟨D,m,K,t⟩
  have : NeZero S.m := inferInstanceAs (NeZero m)
  have a₀ := Ward.central_entry S v w.high i g h w.low w.hop w.ratio (by dsimp [S];omega)
    e w.large z y w.in_zone a p.1
  have j := Ward.polar_bound w.high (Ward.peak_nn _) a₀ c₀ f
    (by unfold phaseIndex;omega) (Ward.form S v) (Ward.inv h S v)
  rw [abs_div,abs_of_pos b,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right j b.le

theorem Wide.outer_polarized (w : Wide d m t D u) (s : Atlas.Covers d m D.c t k false) :
    PolarBound d m D.c t k := by
  obtain ⟨o,R,v,c,h,y,g⟩ := s
  let f := Atlas.mark D m k
  have r : tuned D m f = R.h m + v / Atlas.scale R m := (relocate D m k).symm.trans g
  have b : 0 < beta D.c m t := zero_lt_one.trans_le w.cold
  refine ⟨Ward.amp d (16 * Needle.overhead R 4) / beta D.c m t,?_,?_⟩
  · unfold Ward.amp Ward.capacity Needle.overhead
    positivity
  refine Eventually.of_forall fun n P F l c₀ a => ?_
  rw [relocate D m k]
  refine le_of_tendsto (pulse_limit D (phase_shape n).1 b f (Ward.polar P F)).abs ?_
  filter_upwards [y] with K z
  have p : Sheet.Panel d (2*(m+1)+1) (phaseIndex n+3) false ⟨R,m,K,t⟩ v :=
    ⟨w.low,w.high,(phase_shape n).1,(phase_shape n).2,by simp,w.hop,h,z.1⟩
  have j := Ward.polar_bound p.hi (by unfold Needle.overhead;positivity)
    (Sheet.panel_entry p c r) c₀ a (by unfold phaseIndex;omega)
    (Ward.form _ _) (Ward.inv p.sizeL _ _)
  rw [abs_div,abs_of_pos b,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right j b.le

theorem Wide.polarized (w : Wide d m t D u) (h : k ∈ Atlas.area)
    (p : k < tuned D m u) : PolarBound d m D.c t k := by
  rcases w.left k h p with ⟨v,g,rfl,l⟩|s
  · exact w.toCrossing.polarized l g
  exact w.outer_polarized s

end Z8
end HH
