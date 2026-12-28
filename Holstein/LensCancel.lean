module

public import Holstein.LensMove

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
variable [NeZero N] [NeZero S.m] {b : ℝ} {P : Wall.Dist (Tri.Sample d N L)}
open Z8
open scoped Classical
variable {i j : Sites d L} {w u : Picks S (Sites d L)}

theorem low (p : Law false S v b P) (h : limited w i j) :
    |response S v w i j N| ≤ cap * fade i j := by
  let F (z : Tri.Sample d N L) := packet S v w z * align i j z.1
  let σ := Sheet.flipAt (N:=N) p.hi b (Macro.turn false 1) j
  have n : ∀ z, |F z| ≤ cap * P.w z := p.control w h
  have q (z : Tri.Sample d N L) (e : ¬onNet p.hi b i j z) : F z = -F (σ z) := by
    obtain ⟨k,l⟩ := Sheet.distant (Macro.turn false 1) z e
    have t := move (j:=j) (w:=w) (u:=w) p (Equiv.refl _) z
      (fun i => by simp [change])
    rw [mirror,ite_eq_right (by norm_num [Macro.turn])] at l
    simp only [F,σ,t,align,k,l]
    rw [show cos (arg (Tri.turn N (z.1 j)).2 - arg (z.1 i).2) = _ from
      Tri.half_angle (z.1 j) (z.1 i),mul_neg,neg_neg]
    rfl
  have f := Lens.compare P (onNet p.hi b i j) F (fun z => -F z) σ n
    (fun z => by rw [abs_neg];exact n z) (stays _ _ _) q
  rw [sum_neg_distrib,sub_neg_eq_add,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at f
  exact (le_of_mul_le_mul_left f (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (p.cost i j) cap_pos.le)

theorem high (p : Law true S v b P) (h : limited w i j) (k : limited u i j)
    (σ : Equiv.Perm (Fin S.m)) (s : u i = w i) (t : u j = change true σ (w j)) :
    |response S v w i j N - response S v u i j N| ≤ 2 * (cap * fade i j) := by
  refine le_trans (Lens.compare P (onNet p.hi b i j) _ _
    (Sheet.flipAt p.hi b (Macro.turn true 1) j) (p.control w h) (p.control u k)
    (stays _ _ _) ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (p.cost i j) cap_pos.le) (by norm_num))
  intro z e
  obtain ⟨r,l⟩ := Sheet.distant (Macro.turn true 1) z e
  have q (y) : u y = if groupAt p.hi b j z y then change true σ (w y) else w y := by
    by_cases a : y = i
    · rw [a,s];exact (ite_eq_right (decide_eq_true_iff.not.mpr e)).symm
    by_cases b₁ : y = j
    · rw [b₁,t];exact (ite_eq_left (decide_eq_true (stay (grid p.hi L).stars (troubled b z.1 ∪ z.2) j))).symm
    rw [h _ a b₁,k _ a b₁]
    simp [change]
  rw [move p σ z q,align,align,r,l,mirror,ite_eq_left (by norm_num [Macro.turn])]
  rfl

end Lens
end HH
