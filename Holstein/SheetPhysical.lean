module

public import Holstein.SheetAccount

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


include p c k
theorem physical (F : Roads d L → ℝ) (s : ℂ) :
    finiteZ ⟨D,m,K,t⟩ u F s =
      (Z ⟨R,m,K,t⟩ d L v : ℂ) * summed ⟨R,m,K,t⟩ N v (route s F) := by
  rw [← account p,← tray_sum p.sizeL F _ _ s p.hop p.sizeN,finiteZ,
    Period.clock,Period.clock]
  change cutFlux _ t (Z8.field m t (Z8.tuned D m u)) (Z8.beta D.c m t) _ K s =
    cutFlux _ t (Z8.field m t (R.h m + v / Atlas.scale R m)) (Z8.beta R.c m t) _ K s
  rw [k,c]

theorem scale_sum (F : Roads d L → ℝ) (s : ℂ) :
    finiteZ ⟨D,m,K,t⟩ u F s = (onReal (finiteZ ⟨D,m,K,t⟩ u F) 0 : ℂ) *
      summed ⟨R,m,K,t⟩ N v (route s F) := by
  have f : route 0 F = 0 := by funext i;simp [route]
  rw [← Bend.start,physical p c k,physical p c k F 0,f,unity p,mul_one]

end Sheet
end HH
