module

public import Holstein.MeltChoice

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}

section
omit [NeZero L]

theorem total (h : 0 < τ) (I : Finset (Roads d L)) (C : Finset (Sites d L)) (F : Glow.Field d L) :
    (∑ T ∈ Iᶜ.powerset, blend τ (optionAt I T C) F) =
      absent τ I C F * (normal τ ^ Iᶜ.card * chargeAt τ I F) := by
  have a : normal τ ^ Iᶜ.card * chargeAt τ I F =
      ∏ i ∈ Iᶜ, (mixed τ wet (F i) + mixed τ dry (F i)) := by
    symm
    simp_rw [add_comm (mixed τ wet _),cosine h]
    rw [prod_mul_distrib,prod_const]
    rfl
  rw [a,prod_add,mul_sum]
  exact sum_congr rfl fun T e => blend_split (mem_powerset.mp e) τ C F

theorem total_zero (h : 0 < τ) (g : 0 < Arc.strength τ) (I : Finset (Roads d L)) (F : Glow.Field d L) :
    (∑ T ∈ Iᶜ.powerset, blend τ (optionAt I T ∅) F) =
      Melt.constant τ I * chargeAt τ I F := by
  rw [total h,constant,mul_assoc]
  simp [absent,empty g]

theorem absent_bound (h : 2*π ≤ Arc.strength τ) (g : Arc.strength τ ≤ unit b)
    (I : Finset (Roads d L)) (C : Finset (Sites d L)) (F : Glow.Field d L) :
    absent τ I C F ≤ Rail.pos ((3+2*b)*(foot C).card) * emptyMass τ ^ I.card := by
  let t := fun i : Roads d L => if i ∈ foot C then (3+2*(b:ℝ)) else 0
  have a (i : Roads d L) :
      mixed τ (if i.1 ∈ C then fixed else hole) (F i) ≤ Rail.pos (t i) * emptyMass τ := by
    by_cases v : i.1 ∈ C
    · simpa [v,t,foot] using fixed_cost h g (F i)
    simp [v,t,foot,empty (show 0 < Arc.strength τ by linarith [pi_pos])]
  refine (prod_le_prod (s:=I) fun i _ => a i).trans ?_
  rw [prod_mul_distrib,prod_const,← pos_sum]
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply Rail.pos_mono
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ I) (f:=t)
    (fun i _ _ => by unfold t;split <;> positivity)).trans_eq ?_
  simp [t]
  ring

end

end Melt
end HH
