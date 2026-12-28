module

public import Holstein.PortCommon

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {A V : Type} [Fintype V] {l : Filter A} {m : A → ℕ} {k : ℕ}
    {t : A → Fin k → ℝ} {u : A → V → ℂ} {θ : A → V → ℝ} {U : V → ℂ} {φ : V → ℝ}


def reserve (D : Book ρ₀) (a : Color) (U : ℂ) := ‖(anchor D a U)⁻¹‖ * 2 + 1

theorem reserve_nn (D : Book ρ₀) (a : Color) (U : ℂ) : 0 ≤ reserve D a U := by
  unfold reserve;positivity

theorem reserve_cap (D : Book ρ₀) (a : V → Color) (e : Tendsto u l (𝓝 U)) :
    ∀ᶠ i in l, ∀ v, ‖(anchor D (a v) (u i v))⁻¹‖ * 2 ≤ reserve D (a v) (U v) := by
  refine eventually_all.mpr fun v => ?_
  have d : Continuous (anchor D (a v)) := by unfold anchor damped;fun_prop
  have f := ((((d.tendsto _).comp (tendsto_pi_nhds.mp e v)).inv₀
    (anchor_ne D (a v) (U v))).norm.mul_const 2)
  exact f.eventually_le_const (by unfold reserve;linarith)

def joint (m : ℕ) (D : Book ρ₀) (a : V → Color) (u : V → ℂ) (θ : V → ℝ)
    (t : Fin k → ℝ) (w : V → Fin k → Letter) :=
  univ.expect (fun x : Fin k → Fin m => ∏ v, result D (a v) (u v) (θ v) t (w v) x)

theorem joint_cap (n : ℕ) [NeZero n] (D : Book ρ₀) (a : V → Color) (u : V → ℂ) (θ : V → ℝ)
    {t : Fin k → ℝ} (j : Mesh.legal (List.ofFn t)) (w : V → Fin k → Letter)
    (e : ∀ v, ‖(anchor D (a v) (u v))⁻¹‖ * 2 ≤ reserve D (a v) (U v)) :
    ‖joint n D a u θ t w‖ ≤ (∏ v, reserve D (a v) (U v)) * (∏ _ : V, (6:ℝ))^k := by
  refine (Mark.norm_expect _).trans (expect_le univ_nonempty ?_)
  intro x _
  rw [norm_prod,← prod_pow,← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ =>
    (cap D _ _ _ j _ _).trans (mul_le_mul_of_nonneg_right (e v) (by positivity)))

/-- The two ends of a link use the same label on every occurrence.
Labels shared by multiple cells are averaged only after multiplying. -/
theorem joint_limit (D : Book ρ₀) (a : V → Color) (f : Window l m t) (e : Tendsto u l (𝓝 U))
    (o : Tendsto θ l (𝓝 φ)) (w : V → Fin k → Letter) :
    Tendsto (fun i => joint (m i) D a (u i) (θ i) (t i) w) l
      (𝓝 (∏ v, ∏ j, signal D (a v) (φ v) (w v j))) := by
  refine shared (f:=fun i v => result (m:=m i) D (a v) (u i v) (θ i v) (t i) (w v))
    (C:=fun v => reserve D (a v) (U v) * 6^k) f.big
    (fun i v => invariant _ _ _ _ _ _) ?_ (fun v => average D _ f (tendsto_pi_nhds.mp e v)
      (tendsto_pi_nhds.mp o v) (w v))
  intro v
  obtain ⟨_,_,a'⟩ := f.gap
  filter_upwards [a',f.big.eventually (eventually_gt_atTop 0),reserve_cap D a e] with i j n y x
  let : NeZero (m i) := ⟨n.ne'⟩
  exact (cap D _ _ _ j.1 _ x).trans (mul_le_mul_of_nonneg_right (y v) (by positivity))

end Port
end HH
