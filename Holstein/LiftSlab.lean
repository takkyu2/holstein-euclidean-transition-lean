module

public import Holstein.Slab

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

open Z8
variable {d l L N : ℕ} [NeZero l] [NeZero L] {S : Type}
variable {c H x y : ℝ} {s : Cell.Spin}
variable (p : Meeting c H x y s) (u : ℝ)

variable [NeZero N]

theorem slab (e : l ≤ L) (h : 3 ≤ l) (a : u ∈ zone (32*c)) :
    (pureCell p u d N l).pressure - (160*c+4)*d/l ≤ (pureCell p u d N L).pressure := by
  let D := block d e
  let M := pureCell p u d N L
  let A := pureCell p u d N l
  obtain ⟨z,f⟩ := A.attain
  obtain ⟨w,g⟩ := M.maximizer (a:=.cp) (δ:=1)
    ⟨(.cp,Classical.arbitrary _),rfl⟩ zero_le_one
  have b : M.Control (stiffness c s) (32*c) 1 (turn N) :=
    control p (empty c _ _ _) a
  have t := M.region_upper b g (D:=D) (p:=z.push (fill e))
    (fun _ _ => Wall.Dist.prob_le_one ..)
  have r := z.le fun x _ => slab_energy p u e h x
  rw [Wall.Dist.add,Wall.Dist.const] at r
  have j : A.payoff univ z ≤ M.payoff D (z.push (fill e)) +
      d * (size (Z8.Box d l)*(32*c)/l) := by
    rw [payoff,payoff,show D = block d e from rfl,fill_info,Wall.Dist.pushed,add_assoc]
    exact add_le_add le_rfl r
  have q := M.true_price g
  have k : (D.card:ℝ) = size (Z8.Box d l) := by rw [show D = block d e from rfl,block,card_map,card_univ];rfl
  rw [k,tax,quarter,ite_eq_right (by decide : Color.cp ≠ .sc)] at t
  rw [f] at j
  have v := (size_pos (Z8.Box d l))
  have r' := mul_le_mul_of_nonneg_left (block_area e h M rfl)
    (show 0 ≤ (0:ℝ)+2*(32*c)*1+2*1 by linarith [p.cpos])
  apply le_of_mul_le_mul_left _ v
  change _ * (A.pressure - _) ≤ _ * M.pressure
  change _ * M.area D ≤ _ at r'
  simp only [div_eq_mul_inv] at j r' ⊢
  linarith only [j,t,r',mul_le_mul_of_nonneg_left q v.le]

end Tri
end HH
