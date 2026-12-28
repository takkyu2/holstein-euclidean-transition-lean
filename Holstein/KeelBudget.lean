module

public import Holstein.BoughPatch
public import Holstein.TrunkDebit
public import Holstein.LightCount

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period
variable {ρ₀ : Option Bool} {c : ℝ} {S : Trial ρ₀}

def level (c : ℝ) : ℕ := ⌈√c⌉₊

def cap (b : ℕ) := exp (-(10000000*Trunk.rate b))

theorem cap_pos (b : ℕ) : 0 < cap b := exp_pos _

def intensity (b : ℕ) := min (Gas.Net.dilute/2) (Gas.Net.decay*cap b/256)

theorem intensity_pos (b : ℕ) : 0 < intensity b :=
  lt_min (half_pos Gas.Net.dilute_pos)
    (div_pos (mul_pos Gas.Net.decay_pos (cap_pos _)) (by norm_num))

theorem intensity_le (b : ℕ) : 2*intensity b ≤ Gas.Net.dilute := by
  linarith only [show intensity b ≤ Gas.Net.dilute/2 from min_le_left ..]

theorem intensity_pay (b : ℕ) : 256*intensity b ≤ Gas.Net.decay*cap b := by
  linarith only [show intensity b ≤ Gas.Net.decay*cap b/256 from min_le_right ..]

def requirement (D : Book ρ₀) :=
  Bough.tolerance D (Gas.Net.dilute * intensity (level D.c))

theorem req_pos (D : Book ρ₀) : 0 < requirement D :=
  Fold.accuracy_pos (Shard.bg_ge _) (Prism.cutoff_pos
    (by linarith only [Bough.major_one D]) (div_pos (mul_pos Gas.Net.dilute_pos (intensity_pos _)) (by norm_num)))

def Extra (S : Trial ρ₀) :=
  ∃ ε, Shard.Accurate S ε ∧ ε*Shard.Board.charge S.D ≤ requirement S.D

def Tight (S : Trial ρ₀) := (∃ ε, Shard.Precise S ε) ∧ Extra S

end Keel
end HH
