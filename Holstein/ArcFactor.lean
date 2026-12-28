module

public import Holstein.ArcBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def fac (k x t : ℝ) := exp (-k*gap x t)*rate (x+t)
def pf (k x t : ℝ) := -k*prime x t
def cf (k x t : ℝ) := k*excess x t
def fac₁ (k x t : ℝ) := exp (-k*gap x t) * (pf k x t * rate (x+t)+sin (x+t)/α)
def fac₂ (k x t : ℝ) := exp (-k*gap x t) *
  ((pf k x t ^ 2 + cf k x t) * rate (x+t) + 2*pf k x t*(sin (x+t)/α)+cos (x+t)/α)

theorem rate_der (x : ℝ) : HasDerivAt rate (sin x/α) x := by
  rw [show sin x/α = -(-sin x/α) by ring]
  exact ((Real.hasDerivAt_cos x).div_const α).const_sub 1

theorem fac_der (k x t : ℝ) :
    HasDerivAt (fun s => fac k s t) (fac₁ k x t) x := by
  convert (((gap_s x t).const_mul (-k)).exp).mul
    ((rate_der (x+t)).comp_add_const x t) using 1
  all_goals first | rfl | (unfold fac₁ pf;ring)

theorem pf_der (k x t : ℝ) :
    HasDerivAt (fun s => pf k s t) (cf k x t) x := by
  unfold cf
  rw [← neg_mul_neg]
  exact (prime_s x t).const_mul (-k)

theorem fac₁_der (k x t : ℝ) :
    HasDerivAt (fun s => fac₁ k s t) (fac₂ k x t) x := by
  convert (((gap_s x t).const_mul (-k)).exp).mul
    (((pf_der k x t).mul ((rate_der (x+t)).comp_add_const x t)).add
      (((Real.hasDerivAt_sin (x+t)).comp_add_const x t).div_const α)) using 1
  all_goals first | rfl | (simp only [fac₂,Pi.add_apply,Pi.mul_apply,pf];ring)

end Arc
end HH
