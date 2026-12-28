module

public import Holstein.BundleSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] {m k : ℕ}


def pulse (w : P → ℂ) (F : P → Fin m → COp I) := ∑ p, w p • univ.expect (F p)

def visits (h : COp I) (F : P → Fin m → COp I) (t : Fin k → ℝ)
    (p : Fin k → P) (x : Fin k → Fin m) :=
  (List.ofFn fun j => Mesh.run h (t j) * F (p j) (x j)).prod

theorem sequence (h : COp I) (w : P → ℂ) (F : P → Fin m → COp I) (t : Fin k → ℝ) :
    Mesh.seq h (pulse w F) (List.ofFn t) =
    ∑ p : Fin k → P, (∏ j, w (p j)) • univ.expect (visits h F t p) := by
  simp only [Mesh.seq,pulse,List.map_ofFn,Function.comp_def,Finset.mul_sum,mul_smul_comm]
  rw [ordered_sum (fun j p => w p • (Mesh.run h (t j) * univ.expect (F p)))]
  refine sum_congr rfl fun p _ => ?_
  rw [ordered_weight (fun j => Mesh.run h (t j) * univ.expect (F (p j))) (fun j => w (p j))]
  unfold visits
  rw [← ordered_avg (fun j x => Mesh.run h (t j) * F (p j) x)]
  simp only [← mul_expect]

theorem expand (h f : COp I) (w : P → ℂ) (F : P → Fin m → COp I) (t : Fin k → ℝ) :
    Mesh.moment h (pulse w F) f (List.ofFn t) =
    ∑ p : Fin k → P, (∏ j, w (p j)) * univ.expect (fun x =>
      trace (Mesh.run h (idle t) * f * visits h F t p x)) := by
  simp only [Mesh.moment,sequence,Finset.mul_sum,mul_smul_comm,trace_sum,trace_smul,
    smul_eq_mul,← mul_expect,← mean_trace,idle]

end Bundle
end HH
