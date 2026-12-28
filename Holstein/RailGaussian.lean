module

public import Holstein.RailNorm

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}

theorem almost_min {α : Type} [Nonempty α] (f : α → ℝ) (h : ∀ x, 0 ≤ f x) :
    ∃ a, ∀ b, f a ≤ f b + 1 := by
  have a : BddBelow (Set.range f) := ⟨0,by rintro _ ⟨x,rfl⟩;exact h x⟩
  obtain ⟨_,⟨y,rfl⟩,j⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f)
    (lt_add_one (sInf (Set.range f)))
  exact ⟨y,fun b => j.le.trans (add_le_add_left (csInf_le a (Set.mem_range_self b)) _)⟩

theorem gaussian (i : 2 ≤ d) (j : d ≤ 3) (H : Glow.Field d L) :
    (∑' w : Fin d → ℤ, pos (-‖H + wind L w‖^2)) ≤ pos 7 := by
  obtain ⟨z,h⟩ := almost_min (fun w => ‖H+wind L w‖^2) (fun _ => sq_nonneg _)
  let E : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.subRight z
  have e (w : Fin d → ℤ) : pos (-‖H+wind L w‖^2) ≤ pos 1 * pos (-(size (E w):ℝ)) := by
    have y := wind_lower i L (w-z)
    rw [wind_sub,show wind L w-wind L z = (H+wind L w)-(H+wind L z) by abel] at y
    rw [← pos_add]
    apply pos_mono
    change -‖H+wind L w‖^2 ≤ 1 + -(size (w-z):ℝ)
    have a := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (H+wind L w) (H+wind L z)) 2
    linarith only [y,a,h w,sq_nonneg (‖H+wind L w‖-‖H+wind L z‖),
      sq_nonneg ‖H+wind L w‖]
  refine (tsum_le_tsum e).trans ?_
  rw [ENNReal.tsum_mul_left,E.tsum_eq (fun w => pos (-(size w:ℝ)))]
  have v := (sum_size (Fin d)).trans (pos_nat _)
  rw [Fintype.card_fin] at v
  refine (mul_le_mul_of_nonneg_left v bot_le).trans ?_
  rw [← pos_add];exact pos_mono (by linarith only [show (d:ℝ) ≤ 3 by exact_mod_cast j])

end Rail
end HH
