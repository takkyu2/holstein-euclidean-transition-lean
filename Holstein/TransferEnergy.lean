module

public import Holstein.TransferTag

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] {K : ℕ}
    {g : E → Link W} {T : Op (State W K)}


def cost (z : State W K) := ∑ i, atom (z i)
def axialQ (s : Low W) := ∑ i, -sign (s i)
def bias (h : ℝ) (z : State W K) := h * ∑ i, charge (z i)

omit [DecidableEq W] in
theorem ground_cost (K : ℕ) (s : Low W) : cost (ground K s) = 0 := by
  simp [cost,ground,vac,atom]

omit [DecidableEq W] in
theorem gap (z : State W K) (e : z ∉ Set.range (ground K)) : 1/2 ≤ cost z := by
  by_contra! h
  refine e ⟨fun i => (z i).1.2,?_⟩
  funext i
  have a := (single_le_sum (f:=fun j => atom (z j))
    (fun _ _ => atom_nonneg _) (mem_univ i)).trans_lt h
  rcases k : z i with ⟨⟨b,c⟩,n⟩
  rw [k] at a
  change vac (z i).1.2 = _
  rw [k]
  cases b
  · simp only [atom,Bool.false_eq_true,↓reduceIte,add_zero] at a
    have o : n = 0 := by
      apply Fin.ext
      by_contra y
      change n.val ≠ 0 at y
      have r : 1 ≤ (n.val:ℝ) := by exact_mod_cast (show 1 ≤ n.val by omega)
      linarith
    subst n;rfl
  simp only [atom,↓reduceIte] at a
  linarith [Nat.cast_nonneg (α:=ℝ) n.val]

theorem hit_cost (e : Link W) (s : Low W) (p : Exc K) :
    cost (hit e s p) = 1+(p.2.1.val:ℝ)+p.2.2.val := by
  rw [cost,← add_sum_erase _ _ (mem_univ e.x),sum_eq_single e.y]
  · simp only [hit,both_x,both_y,first,second,atom,↓reduceIte];ring
  · intro i h q
    simp [hit,elsewhere _ _ _ _ (mem_erase.mp h).1 q,ground,vac,atom]
  · simp [Ne.symm e.sep]

theorem cost_sum (W : Type) [Fintype W] [DecidableEq W] (K : ℕ) :
    ∑ i : State W K, exp (-cost i) ≤ (8:ℝ)^Fintype.card W := by
  have a : (∑ i : Ion K, exp (-atom i)) ≤ 8 := by
    simpa [show (4:ℝ) * (1 + 1) = 8 by norm_num] using ion_Z (geom_high (show (0:ℝ)<1 by norm_num)) K
  simp only [cost,← sum_neg_distrib,Real.exp_sum]
  rw [← Fintype.prod_sum (κ:=fun _ : W => Ion K) (fun _ i => exp (-atom i)),prod_const,card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) a _

end Transition
end HH
