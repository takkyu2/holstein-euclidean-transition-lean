module

public import Holstein.KeelFrost
public import Holstein.KeelAxial

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L : ℕ} [NeZero L] [NeZero N]
    {j : d ≤ 3} {u v : ℝ} {S : Trial ρ₀} [NeZero S.m]
    {P : Wall.Dist (Tri.Config d N L)}
open scoped Classical

def temp (D : Book ρ₀) := √(stiffness D.c D.s)

omit [NeZero S.m] [NeZero L] in
theorem in_range (S : Trial ρ₀) (g : v ∈ zone (32*S.D.c)) (a : Sites d L → Color) :
    Replica.Within (Shard.radius S.D) (tags a (v / Period.slope S.D) 0) := by
  have b : 0 < Period.slope S.D := S.D.slope
  constructor
  · intro i
    change ‖((v / Period.slope S.D:ℝ):ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos b,Shard.radius]
    exact (div_le_div_of_nonneg_right
      ((abs_le.mpr g).trans (le_add_of_nonneg_right zero_le_one)) b.le).trans
        (le_add_of_nonneg_right (by positivity))
  intro i
  change |(0:ℝ)| ≤ _
  simpa only [abs_zero] using (Shard.radius_pos S.D).le

theorem temp_sq (D : Book ρ₀) : (temp D)^2 = stiffness D.c D.s :=
  Real.sq_sqrt ((by have := D.positive;positivity : 0 ≤ 2*D.c/9).trans (lower D))

theorem cold (D : Book ρ₀) (f : Atlas.Fits D) (a : Frost D.c) :
    Melt.Rule (level D.c) (temp D) := by
  have t := lower D
  have p := D.positive
  refine a.2 _ (sqrt_pos_of_pos (by linarith only [p,t])) (by rw [temp_sq];exact t) ?_
  rw [temp_sq,stiffness]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith [D.latitude]) f.2)

end Keel
end HH
