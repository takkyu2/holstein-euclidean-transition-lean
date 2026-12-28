module

public import Holstein.WardForm
public import Holstein.NeedleCross

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

open Period
variable {d L : ℕ} [NeZero L] {Q : (Roads d L → ℝ) → ℝ}
    {H : (Roads d L → ℝ) →L[ℝ] (Roads d L → ℝ) →L[ℝ] ℝ}
    (h : ∀ F, Q F = H F F) (s : ∀ F G, H F G = H G F)
    (F G : Roads d L → ℝ) (i j : Roads d L)


def entry (Q : (Roads d L → ℝ) → ℝ) (i j : Roads d L) :=
  (Q (Needle.probe i j false) - Q (Needle.probe i j true))/4

omit [NeZero L]

theorem at_entry : F = ∑ i, F i • Needle.dot i := by
  funext j
  simp [Finset.sum_apply,Needle.dot]

include h s

theorem on_basis : entry Q i j = H (Needle.dot i) (Needle.dot j) := by
  have e : Needle.probe i j false = Needle.dot i + Needle.dot j := by
    funext k; simp [Needle.probe,sign]
  have f : Needle.probe i j true = Needle.dot i - Needle.dot j := by
    funext k; simp [Needle.probe,sign,sub_eq_add_neg]
  rw [entry,e,f,h,h]
  simp only [map_add,map_sub,_root_.add_apply,_root_.sub_apply,
    s (Needle.dot j) (Needle.dot i)]
  ring

theorem row_val :
    H (Needle.dot i) F = ∑ j, F j * entry Q i j := by
  conv_lhs => rw [at_entry F,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,on_basis h s]

end Ward
end HH
