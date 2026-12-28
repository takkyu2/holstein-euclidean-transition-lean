module

public import Holstein.OscRelative

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}

def moment {I : Type} [Fintype I] [DecidableEq I] (A : Op I) (β : ℝ) (F : Op I) :=
  (∑ i, (kernel A β i) ⬝ᵥ ((Fᵀ * F) i)) / Macro.part A β

theorem gibbs {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A U : Op I} (a : Aᵀ = A) (s : Resolves A U) (β : ℝ) (F : Op I) :
    moment A β F = Heat.average A U β (fun i => mass (F *ᵥ U i)) := by
  rw [moment,show Macro.part A β = Heat.Z A U β from Z_eq a (complete a) s β,
    div_eq_iff (Z_pos ..).ne',normalize_trace,Macro.kernel_mix a s]
  change hs _ _ = _
  rw [hs_mix]
  simp only [ev_mul,transpose_transpose,← mass_dot]

def motion (w : Edge X → ℝ) (t β μ : ℝ) (K : ℕ) :=
  moment (ham K w t μ) β (coordinate X K)

def displacement (w : Edge X → ℝ) (t β μ : ℝ) :=
  limUnder atTop (motion w t β μ)

variable [Nonempty X]

theorem motion_limit (a : Budget w D) (p : 2 ≤ β) (t μ : ℝ) :
    Tendsto (motion w t β μ) atTop (𝓝 (displacement w t β μ)) := by
  choose R f using fun k => exists_frame k w t
  have v : motion w t β μ = intensityAt w t μ β R (coordinate X) :=
    funext fun k => gibbs (ham_sym ..) ((f k).eigen μ) β _
  rw [displacement,v]
  exact linear_limit (coordinate_linear X) a p f μ

end Osc
end HH
