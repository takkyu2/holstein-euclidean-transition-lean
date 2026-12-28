module

public import Holstein.BoardPrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (b : Bool) (I A : Finset V)
variable (B : Finset V)
variable (S : Trial ρ₀) (z : V → Sew.Tag)


structure Small : Prop where
  sites : ∀ A, (M.pool b I A).card ≤ 128
  edges : (M.inner b I).card ≤ 128
  ports : (M.wires b I).card ≤ 48

theorem close (c : M.Small b I) {ε : ℝ} (u : Accurate S ε)
    (n : Neat M.g) (a : Within (radius S.D) z) :
    ‖M.duo b I A B S z - M.standardFee b I A B S.D z‖ ≤ ε := by
  rw [fee_eq,duo]
  apply le_of_lt
  refine duet_close _ _ _ _ S b u.approx (by norm_num) ?_ ?_ ?_
    (M.graph_neat b I A n) (M.graph_neat b I B n)
    ⟨fun _ => (reflected (!b) a).tilt _,fun _ => (reflected (!b) a).angle _⟩
    ⟨fun _ => (reflected b a).tilt _,fun _ => (reflected b a).angle _⟩
  · simp only [Fintype.card_coe]
    have := c.sites A;have := c.sites B;omega
  · simp only [Fintype.card_coe]
    have := Nat.mul_le_mul (c.sites A) (c.sites B)
    have := c.edges
    omega
  rw [Fintype.card_coe]
  exact c.ports.trans (by norm_num)

omit [DecidableEq E] in
theorem inner_bound (D : Book ρ₀) (k : (M.inner b I).card ≤ 128) :
    (∑ i ∈ M.inner b I, basic M.g D z i) ≤ 128 * budget D := by
  refine (sum_le_sum (fun i _ => (le_abs_self _).trans
    (cost_bound D true (z (M.g i).1) (z (M.g i).2)))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast k) (zero_le_one.trans (budget_ge D))

theorem repeat_bound (c : M.Small b I) (i : ↥(M.wires b I)) :
    repeats (M.wireAt b I A) (M.wireAt b I B) i ∈ Set.Icc (0:ℝ) 128 := by
  rw [repeats,mult,Set.mem_Icc]
  refine ⟨Nat.cast_nonneg _,?_⟩
  have j : (univ : Finset ↥(M.wires b I)).card ≤ 128 := by
    rw [card_univ,Fintype.card_coe];exact c.ports.trans (by decide)
  exact_mod_cast (card_filter_le _ _).trans j

end Shard.Board
end HH
