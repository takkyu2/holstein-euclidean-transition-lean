module

public import Holstein.CompareCube

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {δ η K R w : ℝ} {p q : Dist (V → S)}

open scoped Classical


def signal (b : Phase.Color) : ℝ := if b = .sc then 1 else 0

structure Across (N : Model V S) (v ε : ℝ) : Prop where
  dirs : M.dirs = N.dirs
  col : M.col = N.col
  cost : M.cost = N.cost
  vary : ∀ x, |M.site x - N.site x - v * signal (M.col (x 0))| ≤ ε * |v|

variable {N : Model V S} {v ε : ℝ}

omit [DecidableEq V] [Fintype V] [Fintype S] in
theorem Across.swap (u : M.Across N v ε) : N.Across M (-v) ε := by
  refine ⟨u.dirs.symm,u.col.symm,u.cost.symm,fun x => ?_⟩
  rw [← u.col,abs_neg v,← abs_neg (N.site _ - _ - _)]
  convert u.vary x using 2
  ring

omit [Fintype S] [Fintype V] [DecidableEq V] in
theorem Across.point (u : M.Across N v ε) (x : V → S) (a : Phase.Color) :
    M.site x - N.site x - v * signal a ≤ ε*|v| + |v| * M.miss a (x 0) := by
  refine (show M.site x - N.site x - v * signal a =
      M.site x - N.site x - v*signal (M.col (x 0)) +
        v*(signal (M.col (x 0)) - signal a) by ring).trans_le ?_
  refine add_le_add (le_trans (le_abs_self _) (u.vary x)) ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg v)
  unfold signal miss
  split_ifs <;> norm_num <;> grind

theorem Across.law (u : M.Across N v ε) (b : M.Concentrated univ a δ p) :
    M.payoff univ p - N.payoff univ p - size V*(v*signal a) ≤
      size V*((ε+δ)*|v|) := by
  have i (j : V) :
      p.avg (fun x => M.site (shiftSite j x) - N.site (shiftSite j x) - v*signal a) ≤
        (ε+δ)*|v| := by
    have t := p.le (fun x _ => u.point M (shiftSite j x) a)
    simp only [shiftSite,add_zero,Dist.add,Dist.const,Dist.scale,avg_miss] at t
    refine t.trans ?_
    rw [add_mul,mul_comm δ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (b j (mem_univ _)) (abs_nonneg _))
  have s := sum_le_sum (s:=univ) fun j _ => i j
  simp only [Dist.sub,Dist.const,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at s
  rw [payoff,payoff]
  unfold energy
  simp only [full_inner,expense,links,u.dirs,u.cost,bodies,Dist.sub,Dist.sum,size]
  linarith only [s]

end Model

end Wall
end HH
