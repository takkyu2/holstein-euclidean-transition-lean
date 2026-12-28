module

public import Holstein.DoubleDuo
public import Holstein.BoardSize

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
variable (B : Finset V) (S : Trial ρ₀) (z : V → Sew.Tag)


theorem echo_bound {U W G : Type} [DecidableEq U] [DecidableEq W] [Fintype G]
    (D : Book ρ₀) (p : G → U) (q : G → W) (x : U → Sew.Tag) (y : W → Sew.Tag)
    (a : Fintype.card G ≤ 128) :
    echoPrice D p q x y ≤ 128 * (128 * budget D) := by
  have h : 0 ≤ budget D := zero_le_one.trans (budget_ge _)
  refine (sum_le_sum (g:=fun _ => 128 * budget D) ?_).trans ?_
  · intro i _
    have g : repeats p q i ≤ 128 := by
      rw [repeats,mult]
      exact_mod_cast (card_filter_le _ _).trans (by rwa [card_univ])
    have n : 0 ≤ repeats p q i := by rw [repeats,mult];positivity
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (cost_bound ..)) n).trans
      (mul_le_mul_of_nonneg_right g h)
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast a) (by positivity)

theorem twin_bound (c : M.Small b I)
    {ε : ℝ} (u : Accurate S ε) (n : Neat M.g) (a : Within (radius S.D) z) :
    ‖M.twins b I A B S z‖ ≤ limit S.D := by
  have p := c.ports
  have i : Fintype.card (↥(M.wires b I) × Bool) ≤ 128 := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe];omega
  rw [twins]
  refine (norm_le_norm_sub_add _ _).trans (add_le_of_le_sub_right
    ((duet_close (Bend.repeatPort (M.wireAt b I A)) (Bend.repeatPort (M.wireAt b I B))
      (M.dye b I A (tint (!b) z)) (M.dye b I B (tint b z)) S b u.approx (by norm_num) ?_ ?_ (i.trans (by norm_num))
      (M.graph_neat b I A n) (M.graph_neat b I B n)
      ⟨fun _ => (reflected (!b) a).tilt _,fun _ => (reflected (!b) a).angle _⟩
      ⟨fun _ => (reflected b a).tilt _,fun _ => (reflected b a).angle _⟩).le.trans ?_))
  rotate_left 2
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),core_fee,core_fee]
    have y := M.inner_bound b I (tint (!b) z) S.D c.edges
    have j := M.inner_bound b I (tint b z) S.D c.edges
    apply le_sub_comm.mpr
    rw [le_sub_iff_add_le]
    refine (add_le_add le_rfl (u.le_one.trans (by norm_num : (1:ℝ) ≤ 2))).trans
      (exp_bound S.D ?_)
    refine (add_le_add (add_le_add y j) (echo_bound _ _ _ _ _ i)).trans ?_
    linarith only [budget_ge S.D]
  · simp only [Fintype.card_coe]
    have := c.sites A;have := c.sites B;omega
  simp only [Fintype.card_coe]
  have := Nat.mul_le_mul (c.sites A) (c.sites B)
  have := c.edges
  omega

end Shard.Board
end HH
