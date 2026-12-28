module

public import Holstein.Matching
public import Holstein.LabelMean
public import Holstein.SignedProduct

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Mark

theorem collision_limit (k : ℕ) (C : ℝ) :
    Tendsto (fun m => 8*C^2*collision k m) atTop (𝓝 0) := by
  have b : Tendsto (fun m : ℕ => (2:ℝ)*m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have z := (tendsto_const_nhds (x:= (k:ℝ) * ((k-1:ℕ):ℝ))).div_atTop b
  simpa only [collision,mul_zero] using z.const_mul (8*C^2)

theorem small_l2 (k : ℕ) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 1 < m ∧
      (∀ f : (Fin k → Fin m) → ℂ, Symmetric f → (∀ x, ‖f x‖ ≤ C) →
        univ.expect (fun x => ‖f x - univ.expect f‖^2) < ε) ∧
      (∀ g : (Option (Fin k) → Fin m) → ℂ, Symmetric g → (∀ x, ‖g x‖ ≤ C) →
        ∀ j, univ.expect (fun x => ‖g (headLabel j x) - univ.expect g‖^2) < ε) := by
  filter_upwards [eventually_gt_atTop 1,(collision_limit k C).eventually_lt_const he,
    (collision_limit (k+1) C).eventually_lt_const he] with m hm p q
  let : NeZero m := ⟨by omega⟩
  refine ⟨hm,fun f a b => (mean_square a b).trans_lt ?_,
    fun g a b j => (pinned_mean_square a b j).trans_lt ?_⟩
  · rwa [Fintype.card_fin]
  · rwa [Fintype.card_fin]

end Mark
end HH
