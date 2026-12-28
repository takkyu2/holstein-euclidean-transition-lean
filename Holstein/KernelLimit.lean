module

public import Holstein.PositiveTime

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {t μ D β : ℝ} {w : Edge X → ℝ} {U : Op (Basis X K)}

variable {T : Type} {l : Filter T} {i j : T → ℕ}
variable [Nonempty X]

theorem bridge (hw : Budget w D) (t μ : ℝ) (hb : 0 < β) (h : ∀ p, i p ≤ j p)
    (a : Tendsto i l atTop) :
    Tendsto (fun p => ∑ u, mass (pad (grow (h p)) (half w t μ β (i p)) u -
      half w t μ β (j p) u)) l (𝓝 0) := by
  have z := positive_limit hw hb t μ
  have r := (z.comp (tendsto_atTop_mono h a)).sub (z.comp a)
  rw [sub_self] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
    (fun p => sum_nonneg fun _ _ => mass_nonneg _) (fun p => ?_)
  exact root_dist (grow_inj (h p)) (same_ham (h p) w t μ) (complete (ham_sym ..)).1
    (complete (ham_sym ..)) (ham_sym ..) β

theorem close_kernels (hw : Budget w D) (t μ : ℝ) (hb : 0 < β) (h : ∀ p, i p ≤ j p)
    (a : Tendsto i l atTop) :
    Close l (fun p => complexify (pad (grow (h p)) (kernel (ham (i p) w t μ) β)))
      (fun p => complexify (kernel (ham (j p) w t μ) β)) := by
  have z := positive_limit hw hb t μ
  have g := bridge hw t μ hb h a
  have r : Tendsto (fun p => ∑ v, mass (pad (grow (h p)) (half w t μ β (i p)) v))
      l (𝓝 (partition w t μ β)) := by
    simp_rw [pad_mass (grow_inj _),half_mass]
    exact z.comp a
  have s : Tendsto (fun p => ∑ v, mass (half w t μ β (j p) v)) l (𝓝 (partition w t μ β)) := by
    simp_rw [half_mass]
    exact z.comp (tendsto_atTop_mono h a)
  refine (close_hs r s g).rewrite (fun p => ?_) (fun p => ?_)
  · rw [← pad_mul (grow_inj (h p)),half_square]
  · rw [half_square]

end Word
end HH
