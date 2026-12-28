module

public import Holstein.ShardTube

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)


structure Accurate (S : Trial ρ₀) (ε : ℝ) : Prop where
  pos : 0 < ε
  tiny : ε * limit S.D ≤ 1/2
  approx : Uniform S 20000 (radius S.D) ε

variable {S : Trial ρ₀} {ε : ℝ}

theorem Accurate.le_one (u : Accurate S ε) : ε ≤ 1 := by
  have y := mul_le_mul_of_nonneg_left (ge_one S.D) u.pos.le
  linarith only [y,u.tiny]

def correction (S : Trial ρ₀) (z : V → Sew.Tag) (i : E) :=
  dyad g S z i * (exp (-basic g S.D z i) : ℝ)

omit [DecidableEq V] [DecidableEq E] in
theorem basic_bound (D : Book ρ₀) (z : V → Sew.Tag) (i : E) :
    ‖((exp (-basic g D z i) : ℝ) : ℂ)‖ ≤ limit D := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have a : -basic g D z i ≤ budget D := (neg_le_abs _).trans (cost_bound ..)
  have e := exp_bound D (t:=-basic g D z i) (by linarith [budget_ge D])
  linarith

variable {g} {z : V → Sew.Tag}

theorem dyad_close (u : Accurate S ε) (n : Neat g) (a : Within (radius S.D) z) (i : E) :
    ‖dyad g S z i - (exp (basic g S.D z i) : ℝ)‖ ≤ ε := by
  have v : Fintype.card ↥(keys g ∅ {i}) ≤ 20000 := by
    rw [Fintype.card_coe]
    exact (keys_card ..).trans (by simp)
  have s : Within (radius S.D) (tags g ∅ {i} z) :=
    ⟨fun _ => a.tilt _,fun _ => a.angle _⟩
  have h := Replica.direct _ S u.approx (by norm_num) v (by simp) (simple g ∅ {i} n) s
  rw [value,sum_singleton] at h
  exact h.le

theorem correction_close (u : Accurate S ε) (n : Neat g) (a : Within (radius S.D) z) (i : E) :
    ‖correction g S z i - 1‖ ≤ ε * limit S.D := by
  have d : correction g S z i - 1 = (dyad g S z i - (exp (basic g S.D z i) : ℝ)) *
      (exp (-basic g S.D z i) : ℝ) := by
    rw [correction,sub_mul,← Complex.ofReal_mul,← exp_add,add_neg_cancel,exp_zero,Complex.ofReal_one]
  rw [d,norm_mul]
  exact mul_le_mul (dyad_close u n a i) (basic_bound _ _ _ _) (norm_nonneg _) u.pos.le

end Shard
end HH
