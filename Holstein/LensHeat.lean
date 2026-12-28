module

public import Holstein.LensEntry

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
open Z8
variable {X : Type} [Fintype X] [DecidableEq X] {m K : ℕ}
    {i j : Sites d L} {s t : Basis (Index d m L) K}
variable [NeZero m] {β μ r : ℝ} {U : Op (Basis (Index d m L) K)}

def molten (m K : ℕ) [NeZero m] (r β μ : ℝ) (i j : Sites d L) (x y : Site (Fin m)) :=
  ∑ s, ∑ t, kernel (HH.ham K (wire d m L) r μ) β s t * atomic K i j x y s t

theorem hot (h : Frame (wire d m L) r U) (β μ : ℝ) (i j : Sites d L)
    (x y : Site (Fin m)) :
    hotCorrelation (wire d m L) r β μ U true (leg i x) (leg j y) =
      molten m K r β μ i j x y / Macro.part (HH.ham K (wire d m L) r μ) β := by
  have a := h.eigen μ
  symm
  rw [hotCorrelation,of_apply,molten]
  rw [show Macro.part (HH.ham K (wire d m L) r μ) β = Heat.Z _ U β from
    Z_eq (ham_sym ..) (complete (ham_sym ..)) a β,div_eq_iff (Z_pos ..).ne',normalize_trace,
    Macro.kernel_mix (ham_sym ..) a]
  change hs _ (atomic K i j x y) = _
  rw [hs_mix]
  simp only [atomic,ev_mul,transpose_transpose]
  rfl

variable (R : Trial ρ₀) [NeZero R.m] (u : ℝ)

theorem four (e : i ≠ j) (x y : Site (Fin R.m)) :
    amount R u (listen i j (some x) (some y)) i j - amount R u (listen i j (some x) none) i j -
    amount R u (listen i j none (some y)) i j + amount R u (listen i j none none) i j =
      (R.t^2 * (2*size (Fin R.m))⁻¹^2) *
        molten R.m R.K R.t R.time (field R.m R.t (atU R u)) i j x y := by
  simp only [amount,molten,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [← mul_sub,← mul_sub,← mul_add,← sub_mul,← sub_mul,← add_mul,diff_test R s t e,
    mul_assoc (R.t^2),filter_entry e]
  ring

end Lens
end HH
