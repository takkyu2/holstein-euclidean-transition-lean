module

public import Holstein.WardRoad
public import Holstein.RingShell

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

open Period Z8
variable {d L : ℕ} [NeZero L] (h : 4 ≤ L)
    (F : Roads d L → ℝ) (x : Sites d L) (j : Roads d L) (u : ℝ)


def layer (r : ℕ) := univ.filter fun y => sep x y = r

theorem layer_card (r : ℕ) : (layer x r).card ≤ (2*(r+1))^d := by
  let code (y : ↥(layer x r)) (k : Fin d) : Bool × Fin (r+1) :=
    (nearEnd (x k - y.val k), ⟨wrap (x k - y.val k), by
      have p : wrap (x k - y.val k) ≤ sep x y.val :=
        Finset.le_sup (f:=fun i => wrap (x i - y.val i)) (mem_univ k)
      exact Nat.lt_succ_of_le (p.trans_eq (mem_filter.mp y.property).2)⟩)
  have h : Function.Injective code := by
    intro y z e
    refine Subtype.ext (funext fun i => sub_right_inj.mp (distinguish
      (congrArg Prod.fst (congrFun e i)) (congrArg (fun p => p.2.val) (congrFun e i))))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code h

def radiusCost (r : ℕ) : ℝ := r * exp (-(r:ℝ)/8)

theorem layer_bound (t : d ≤ 3) (r : ℕ) :
    (layer x r).card * radiusCost r ≤ 8 * 65^4 * exp (-(r:ℝ)/16) := by
  have a : ((layer x r).card:ℝ) ≤ (2*((r:ℝ)+1))^3 := by
    exact_mod_cast ((layer_card x r).trans (Nat.pow_le_pow_right (by omega) t))
  have v : (r:ℝ)+1 ≤ 65 * exp (r/64) := by
    linarith [add_one_le_exp ((r:ℝ)/64),Nat.cast_nonneg (α:=ℝ) r]
  unfold radiusCost
  calc
    _ ≤ (2*(65 * exp (r/64)))^3 * ((65 * exp (r/64))*exp (-(r:ℝ)/8)) :=
      mul_le_mul (a.trans (by gcongr)) (by gcongr;linarith) (by positivity) (by positivity)
    _ = _ := by
      rw [← show 4*((r:ℝ)/64)+ -(r:ℝ)/8 = -(r:ℝ)/16 by ring,exp_add,
        show exp (4*((r:ℝ)/64)) = exp (r/64)^4 by simpa using exp_nat_mul ((r:ℝ)/64) 4]
      ring

end Ward
end HH
