module

public import Holstein.WardAttach
public import Holstein.WardSmooth
public import Holstein.WardLine
public import Holstein.BendNow

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

open Period Bend Sew
variable {d L : ℕ} [NeZero L] (S : Run) [NeZero S.m] (v : ℝ) (F : Roads d L → ℝ)


def curve (F : Roads d L → ℝ) := curvature (finiteZ S v F)

def Form (Q : (Roads d L → ℝ) → ℝ) :=
  ∃ H : (Roads d L → ℝ) →L[ℝ] (Roads d L → ℝ) →L[ℝ] ℝ,
    (∀ F, Q F = H F F) ∧ ∀ F G, H F G = H G F

theorem form : Form (d:=d) (L:=L) (curve S v) := by
  let w := Z8.wire d S.m L
  let μ := Z8.field S.m S.t (atU S v)
  let f := sheet w S.t μ S.time S.K
  let g := fun A => -log (f (push d L S.m A))
  have h : ContDiffAt ℝ 2 g 0 := by
    have a : ContDiff ℝ 2 (fun A => f (push d L S.m A)) :=
      (smooth w S.t μ S.time S.K).comp (push d L S.m).contDiff
    exact (a.contDiffAt.log (ne_of_gt ((exp_pos _).trans_le
      (cut_real _ _ _ _ _ _ _).2))).neg
  let H := fderiv ℝ (fderiv ℝ g) 0
  refine ⟨(2:ℝ)⁻¹ • (H+H.flip),?_,?_⟩
  · intro A
    have j : Product.action (finiteZ S v A) = fun s : ℝ => g (s • A) := by
      funext s
      have k : peierls (push d L S.m (s • A)) 1 = peierls (Bend.attach A S.m) s := by
        rw [map_smul]
        change peierls (s • Bend.attach A S.m) 1 = _
        funext e r; simp [peierls]
      simp only [g,f,Product.action,sheet,onReal,finiteZ,cutFlux,Complex.ofReal_one,k]
      rfl
    rw [curve,curvature,j,second_line h]
    change H A A = (2:ℝ)⁻¹ * (H A A + H A A)
    ring
  intro A B
  change (2:ℝ)⁻¹ * (H A B + H B A) = (2:ℝ)⁻¹ * (H B A + H A B)
  rw [add_comm]

end Ward
end HH
