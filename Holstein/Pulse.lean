module

public import Holstein.WardRow
public import Holstein.ResponseZ
public import Holstein.CrossNeedle

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z a b : ℝ}
variable {D : Junction}
open Period Product
variable {L : ℕ} [NeZero L]


def pulse (m : ℕ) [NeZero m] (c t k : ℝ) (F : Roads d L → ℝ) :=
  response (wire d m L) t (field m t k) (beta c m t) (Bend.attach F m)

theorem pulse_limit (D : Junction) (h : 3 ≤ L) (b : 0 < beta D.c m t) (v : ℝ)
    (F : Roads d L → ℝ) :
    Tendsto (fun K => Ward.curve ⟨D,m,K,t⟩ v F / beta D.c m t) atTop
      (𝓝 (pulse m D.c t (tuned D m v) F)) := by
  have p (K) : Ward.curve ⟨D,m,K,t⟩ v F =
      curvature (cutFlux (wire d m L) t (field m t (tuned D m v)) (beta D.c m t)
        (Bend.attach F m) K) := by
    rw [Ward.curve,Bend.finiteZ,Period.clock]
    rfl
  simp only [p,pulse]
  exact (flux_limit d m h t (field m t (tuned D m v)) b (Bend.attach F m)).1

theorem pulse_scale (D : Junction) (h : 3 ≤ L) (b : 0 < beta D.c m t) (v s : ℝ)
    (F : Roads d L → ℝ) :
    pulse m D.c t (tuned D m v) (s • F) = s^2 * pulse m D.c t (tuned D m v) F := by
  refine tendsto_nhds_unique (pulse_limit D h b v _)
    (((pulse_limit D h b v F).const_mul (s^2)).congr ?_)
  intro K
  obtain ⟨H,r,_⟩ := Ward.form (d:=d) (L:=L) ⟨D,m,K,t⟩ v
  rw [r,r,map_smul,map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

end Z8
end HH
