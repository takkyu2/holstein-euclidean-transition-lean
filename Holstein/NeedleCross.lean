module

public import Holstein.NeedleSample

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Needle

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard

open Period Tri Wall Web
variable {d N L : ℕ} [NeZero L] (S : Run) {w : ℝ} (v : ℝ) {b : d ≤ 3}
    {A : Finset (Sites d L)} {x : Config d N L} {q r : Roads d L → ℂ}
    {φ : Sites d L → Bool}
variable (P : ℝ)


open scoped Classical

def dot (i k : Roads d L) := if k = i then (1:ℝ) else 0
def probe (i j : Roads d L) (l : Bool) (k : Roads d L) := dot i k + sign l * dot j k
def route (s : ℂ) (F : Roads d L → ℝ) := fun k => s * F k

theorem crossing (k : w ≤ 0) (i j : Roads d L) (s : ℂ)
    (t : Sample d N L) (n : ¬ onNet b w i.1 j.1 t) :
    tilt S v P (route s (probe i j true)) (flipAt b w i.1 j.1 t) =
      tilt S v P (route s (probe i j false)) t := by
  have f : groupAt b w j.1 t i.1 = false := decide_eq_false n
  have a : groupAt b w j.1 t j.1 = true := decide_eq_true (stay _ _ _)
  refine alter S v P (b:=b) (φ:=fun l => groupAt b w j.1 t l && !(groupAt b w j.1 t i.1))
    k ?_ ?_
  · intro x u y g z r
    dsimp only
    rw [show groupAt b w j.1 t y = groupAt b w j.1 t z from flag_on _ _ _ _ u _ g _ r]
  intro l _
  have d : i ≠ j := fun e => n (by rw [e];exact stay _ _ _)
  by_cases p : l = i
  · simp [route,probe,dot,p,d,streets,f]
  by_cases r : l = j
  · simp [route,probe,dot,r,d.symm,streets,f,a,sign]
  simp [route,probe,dot,p,r]

end Needle
end HH
