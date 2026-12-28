module

public import Holstein.WardStep

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {e : Edge X} {x y : Basis X K} (p : Site X → ℝ)
variable (F G : Edge X → ℝ) (s : ℂ)


def scale (x : Basis X K) := Complex.exp (-Complex.I * s * height p x / 2)

theorem unit (h : G e = F e + Gauge.slope p e) (r γ : Bool) :
    (peierls G s e r • complexify (JW e (Bridge.inbound K r γ))) x y * scale p s y =
    scale p s x * (peierls F s e r • complexify (JW e (Bridge.inbound K r γ))) x y := by
  simp only [Matrix.smul_apply,smul_eq_mul,complexify,map_apply]
  by_cases a : JW e (Bridge.inbound K r γ) x y = 0
  · simp [a]
  rw [mul_right_comm,← mul_assoc,scale,scale,peierls,peierls,← Complex.exp_add,
    ← Complex.exp_add,h]
  have d := move p r γ a
  have f : (height p x:ℂ) - height p y = sign r * (Gauge.slope p e:ℂ) := by exact_mod_cast d
  rw [show (height p x:ℂ) = sign r * (Gauge.slope p e:ℂ) + height p y by linear_combination f]
  push_cast;ring_nf

theorem parallel (h : G e = F e + Gauge.slope p e) (x y : Basis X K) :
    edgeC K e (peierls G s e) x y * scale p s y =
    scale p s x * edgeC K e (peierls F s e) x y := by
  simp only [edgeC,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun r _ => sum_congr rfl fun γ _ => unit p F G s h r γ

def gradient (p : Site X → ℝ) (F G w : Edge X → ℝ) := ∀ e, w e ≠ 0 → G e = F e + Gauge.slope p e

theorem total_motion {w : Edge X → ℝ} (h : gradient p F G w) (x y : Basis X K) :
    kineticC K w (peierls G s) x y * scale p s y =
    scale p s x * kineticC K w (peierls F s) x y := by
  simp only [kineticC,Matrix.sum_apply,Matrix.smul_apply,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases d : w e = 0
  · rw [d,zero_smul,zero_smul]
  rw [parallel p F G s (h e d)]

end Ward
end HH
