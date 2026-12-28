module

public import Holstein.WardEntry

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


def Invariant (Q : (Roads d L → ℝ) → ℝ) :=
  ∀ F (p : Sites d L → ℝ), Q (F+diff p) = Q F

theorem inv (t : 3 ≤ L) (S : Sew.Run) [NeZero S.m] (v : ℝ) :
    Invariant (L:=L) (d:=d) (curve S v) := by
  intro A p
  exact congrArg curvature (funext fun s => gauge _ _ _ s _ _ _ _ (along t A p S.m) S.K)

theorem row (a : Form Q) (b : Invariant Q) (p : Sites d L → ℝ) :
    ∑ j, diff p j * entry Q i j = 0 := by
  obtain ⟨H,h,s⟩ := a
  rw [← row_val h s]
  have e := b 0 p
  rw [zero_add,h,h,map_zero] at e
  have f := b (Needle.dot i) p
  simp only [h,map_add,_root_.add_apply,e,s (diff p) (Needle.dot i)] at f
  linarith

omit [NeZero L] in
theorem quadratic (a : Form Q) :
    Q F = ∑ i, F i * ∑ j, F j * entry Q i j := by
  obtain ⟨H,h,s⟩ := a
  rw [h]
  conv_lhs => arg 1; rw [at_entry F,map_sum]
  rw [_root_.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul,_root_.smul_apply,smul_eq_mul,row_val h s]

end Ward
end HH
