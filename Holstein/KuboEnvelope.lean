module

public import Holstein.KuboBand

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {I : Type} [Fintype I] [DecidableEq I] {H U A B : Op I} {β s r : ℝ}

omit [DecidableEq I] in
theorem panel_sub (U A : Op I) (f g : I → I → ℝ) (r : ℝ) :
    panel U A (fun i j => f i j - r * g i j) = panel U A f - r * panel U A g := by
  simpa only [neg_mul,← sub_eq_add_neg] using panel_linear U A f g (-r)

variable [Nonempty I] (a : Hᵀ = H) (u : Resolves H U)

include a u in
theorem compare (A : Op I) (β : ℝ) (t : s ∈ Set.Icc (0:ℝ) 1) :
    Heat.average H U β (fun i => mass (A *ᵥ U i)) -
      s * Heat.average H U β (fun i => ev (U i) (br Aᵀ A)) -
      (s*(1-s)*β) * Heat.average H U β (fun i => ev (U i) (reaction H A)) ≤ band H A β s := by
  rw [band_panel a u,mass_panel u,comm_panel u,reaction_panel a u,← panel_sub,← panel_sub]
  exact panel_mono _ _ (blend_ge H U β t)

include u in
theorem contract (h : Bnd A 1) (β : ℝ) :
    Heat.average H U β (fun i => mass (A *ᵥ U i)) ≤ 1 := by
  refine le_trans ?_ (av_const H U β _).le
  exact av_le _ _ _ fun i => (h.sq (U i)).trans_eq (by rw [u.1.mass_eq,one_pow,mul_one])

include a in
theorem band_bound (h : Bnd A 1) (β : ℝ) (t : s ∈ Set.Icc (0:ℝ) 1) :
    |band H A β s| ≤ 2 := by
  have i := complete a
  rw [band_panel a i]
  have n : 0 ≤ panel (frame H) A (blend H (frame H) β s) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
      (div_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (Z_pos ..).le) (sq_nonneg _)
  rw [abs_of_nonneg n]
  refine (panel_mono _ _ (blend_le H (frame H) β t)).trans ?_
  have q := add_le_add (contract i h β) (contract i h.T β)
  rw [mass_panel i,mass_panel i,flip,one_add_one_eq_two] at q
  simpa only [panel,add_mul,sum_add_distrib] using q

end Kubo
end HH
