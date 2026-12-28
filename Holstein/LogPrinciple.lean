module

public import Holstein.Boltzmann

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

variable {X : Type} [Fintype X] {P Q : X → Prop} {W : X → ℝ} {δ : ℝ}
open scoped Classical

theorem log_boltz (h : ∃ x, P x) {x : X} (g : P x) :
    log ((boltz W P h).w x) = W x - log (normZ W P) := by
  change log (share W P x / normZ W P) = _
  rw [share,ite_eq_left g,log_div (exp_pos _).ne' (normZ_pos W h).ne',log_exp]

theorem law_comparison (p : Dist X) (h : ∃ x, P x) (l : ∀ x, 0 < p.w x → P x) :
    p.avg (fun x => -log (p.w x)) + p.avg W ≤ log (normZ W P) := by
  let q := boltz W P h
  have u := log_score p.nn q.nn (fun x v => (supported W h x).mpr (l x v)) p.total q.total
  have b : p.avg (fun x => log (q.w x)-log (p.w x)) ≤ 0 := u
  have e : p.avg (fun x => log (q.w x)-log (p.w x)) =
      p.avg (fun x => -log (p.w x) + W x - log (normZ W P)) := by
    refine p.eq fun x a => ?_
    unfold q
    rw [log_boltz h (l x a)]
    ring
  rw [e,Dist.sub,Dist.add,Dist.const] at b
  exact sub_nonpos.mp b

theorem boltz_exact (W : X → ℝ) (h : ∃ x, P x) :
    (boltz W P h).avg (fun x => -log ((boltz W P h).w x)) + (boltz W P h).avg W =
      log (normZ W P) := by
  rw [← Dist.add]
  refine ((boltz W P h).eq (g:=fun _ => log (normZ W P)) ?_).trans (Dist.const ..)
  intro x a
  rw [log_boltz h ((supported W h x).mp a)]
  ring

end Wall
end HH
