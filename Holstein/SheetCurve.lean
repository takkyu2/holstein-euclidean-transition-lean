module

public import Holstein.SheetPhysical
public import Holstein.SheetLoss

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

open Bundle Join Replica Needle Product Bend
variable {d N L m K : ℕ} [NeZero L] [NeZero N] [NeZero m] {ρ₀ : Option Bool}
    {R : Book ρ₀} {v t : ℝ} (p : Panel d N L false ⟨R,m,K,t⟩ v)
    {D : Junction} (c : R.c = D.c) {u : ℝ} (k : Z8.tuned D m u = R.h m + v / Atlas.scale R m)


include p c k in
theorem mixed (i j : Roads d L) :
    |Ward.curve ⟨D,m,K,t⟩ u (Needle.probe i j false) -
      Ward.curve ⟨D,m,K,t⟩ u (Needle.probe i j true)| ≤
        32*(2*overhead R 4 * exp (-(Z8.sep i.1 j.1:ℝ)/4)) := by
  let S : Run := ⟨D,m,K,t⟩
  have : NeZero S.m := inferInstanceAs (NeZero m)
  have q (F) : Differentiable ℂ (finiteZ (d:=d) (L:=L) S u F) :=
    finite_diff _ _ _ _ (peierls_holo _) (fun _ => 1) _
  have g : 0 < onReal (finiteZ S u (Needle.probe i j false)) 0 :=
    (exp_pos _).trans_le (cut_real _ _ _ _ _ _ _).2
  refine gap_estimate (q _) (q _) (even_cut _ _ _ _ _ _) (even_cut _ _ _ _ _ _) g
    (Bend.common S u _ _) ?_
  intro s hs
  dsimp only [S] at g ⊢
  rw [scale_sum p c k,scale_sum p c k _ s,
    Bend.common _ _ (Needle.probe i j true) (Needle.probe i j false),← mul_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos g]
  exact mul_le_mul_of_nonneg_left (loss p i j hs) g.le

include p c k in
theorem panel_entry (i j : Roads d L) :
    |Ward.entry (Ward.curve ⟨D,m,K,t⟩ u) i j| ≤
      16 * overhead R 4 * exp (-(Z8.sep i.1 j.1:ℝ)/4) := by
  rw [Ward.entry,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by norm_num)]
  exact (mixed p c k i j).trans_eq (by ring)

include p c k in
theorem norm (h : 4 ≤ L) {F : Roads d L → ℝ} {r : ℝ} (w : Ward.Flat F r) :
    |Ward.curve ⟨D,m,K,t⟩ u F| ≤
      Ward.amp d (16 * overhead R 4) * (r+Ward.toll L) * (L:ℝ)^d := by
  exact Ward.norm_bound h p.hi (Ward.form _ _) (Ward.inv p.sizeL _ _)
    (by unfold overhead;positivity) (panel_entry p c k) w

end Sheet
end HH
