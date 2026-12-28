module

public import Holstein.TrunkIsolate
public import Holstein.TrunkWet

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}

theorem span_size (h : 0 < n) : 9*dimBox n ≤ innerR n := by
  refine (Nat.mul_le_mul_right _ (by decide : 9 ≤ 2^4)).trans ?_
  rw [dimBox,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

omit [NeZero L] in
theorem inside_size (u : Fits b (load q) A n) :
    3*Loop.bulk (Loop.trim q A)+4*dimBox n+2 ≤ innerR n := by
  obtain ⟨r,p,e⟩ := u.2
  rw [trim_mass] at p
  have t : 2^r ≤ dimBox n := Nat.pow_le_pow_right (by decide) (by omega)
  have g := span_size (show 0 < n by omega)
  have j : 1 ≤ dimBox n := Nat.one_le_two_pow
  omega

theorem grad_held (h : 3 ≤ L) {f : Sites d L → ℝ}
    (e : ∀ x, r < sep x z → f x = 0) :
    Loop.held z (r+1) (Glow.grad f) := by
  intro x i j
  have t : sep x z ≤ sep (x+Period.shift i) z +1 := (sep_step h x z i).2
  rw [Glow.grad_eval]
  change f x - f (x+Period.shift i) = 0
  rw [e _ (by omega),e _ (by omega),sub_zero]

omit [NeZero L] in
theorem held_span (e : Loop.held z r F) : F ∈ Globe.spanOn (Glow.box z r) := by
  intro ⟨x,i⟩ h
  exact e x i (lt_of_not_ge fun t => h (mem_filter.mpr ⟨mem_univ _,t⟩))

end Trunk
end HH
