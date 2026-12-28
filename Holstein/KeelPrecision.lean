module

public import Holstein.KeelBudget
public import Holstein.PhysicalPrecision

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period
variable {ρ₀ : Option Bool} {c : ℝ} {S : Trial ρ₀}

theorem precise (D : Book ρ₀) (h : 1000000 ≤ D.c) :
    ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ K in atTop, Tight ⟨D,m,K,t⟩ := by
  let ε := min ((1/2)/Shard.limit D) (requirement D / Shard.Board.charge D)
  have p : 0 < ε := lt_min (div_pos (by norm_num) (Shard.limit_pos _))
    (div_pos (req_pos D) (Shard.Board.charge_pos D))
  have f : ε * Shard.limit D ≤ 1/2 := (le_div_iff₀ (Shard.limit_pos _)).mp (min_le_left ..)
  have g : ε * Shard.Board.charge D ≤ requirement D :=
    (le_div_iff₀ (Shard.Board.charge_pos _)).mp (min_le_right ..)
  filter_upwards [Sew.universal 20000 D (Shard.radius_pos D).le p,Z8.precision D h] with m y z
  filter_upwards [y.curry,z] with t i u
  filter_upwards [i,u] with K v w
  exact ⟨w,ε,⟨p,f,v⟩,g⟩

end Keel
end HH
