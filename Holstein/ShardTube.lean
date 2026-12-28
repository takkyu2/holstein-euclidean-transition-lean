module

public import Holstein.ShardBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) {N : ℕ} (x : V → Tri.Spin N)


open Wall.Model
def radius (D : Book ρ₀) := (rangeField (32*D.c)+1) / Period.slope D + 2*π

theorem radius_pos (D : Book ρ₀) : 0 < radius D := by
  have a : 0 < Period.slope D := D.slope
  have b := D.positive
  unfold radius rangeField
  positivity

theorem angle {N : ℕ} (i : Tri.Dial N) : |Tri.arg i| ≤ 2*π := by
  have h : (i.2.val:ℝ) < N := by exact_mod_cast i.2.isLt
  have p : (0:ℝ) < N := lt_of_le_of_lt (Nat.cast_nonneg _) h
  have h₁ : π*i.2.val/N ≤ π := (div_le_iff₀ p).mpr
    (mul_le_mul_of_nonneg_left h.le pi_pos.le)
  have h₂ : 0 ≤ π*i.2.val/N := by positivity
  unfold Tri.arg
  split <;> rw [abs_of_nonneg (by positivity)] <;> linarith [pi_pos]

omit [DecidableEq V] in
theorem in_radius {u : ℂ} (e : u ∈ Fold.tube S.D.c) :
    Within (radius S.D) (tone S x u) := by
  have a : 0 < Period.slope S.D := S.D.slope
  rw [Fold.tube,Metric.mem_ball,dist_zero_right] at e
  constructor
  · intro i
    change ‖u / (Period.slope S.D:ℂ)‖ ≤ _
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a,radius]
    exact (div_le_div_of_nonneg_right e.le a.le).trans (le_add_of_nonneg_right (by positivity))
  intro i
  exact (angle (x i).2).trans (le_add_of_nonneg_left
    (div_nonneg ((norm_nonneg _).trans e.le) a.le))

omit [DecidableEq V] in
theorem reflected {B : ℝ} {z : V → Sew.Tag} (l : Bool) (a : Within B z) :
    Within B (tint l z) := by
  cases l
  · exact a
  constructor
  · intro i
    simpa only [tint,↓reduceIte,Function.comp_apply,mirror,RCLike.norm_conj] using a.tilt i
  intro i
  simpa only [tint,↓reduceIte,Function.comp_apply,mirror,abs_neg] using a.angle i

end Shard
end HH
