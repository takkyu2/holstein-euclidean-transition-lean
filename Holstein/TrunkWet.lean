module

public import Holstein.TrunkLoad
public import Holstein.TrunkBudget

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

omit [NeZero L] in
theorem wet_bound (h : d ≤ 3) (t : A.card ≤ 2^r) (G : Glow.Field d L)
    (e : ∀ i, |G i| ≤ π) :
    ‖Glow.limitTo (foot A) G‖ ≤ unit (r+4) := by
  have c : ((foot A).card:ℝ) ≤ unit r*4 := by
    rw [foot,card_product,card_univ,Fintype.card_fin]
    unfold unit
    exact_mod_cast Nat.mul_le_mul t (show d ≤ 4 by omega)
  have v := unit_one r
  have u : √((foot A).card:ℝ) ≤ unit r*4 := by
    have : 1 ≤ unit r*4 := by linarith
    exact Real.sqrt_le_iff.mpr ⟨by linarith,c.trans (by nlinarith)⟩
  have j (i : Roads d L) : |Glow.limitTo (foot A) G i| ≤ π := by
    by_cases o : i ∈ foot A
    · rw [Glow.val_on o];exact e _
    rw [Glow.val_off o,abs_zero];exact pi_pos.le
  refine (Loop.field_dom _ _ (fun _ y => Glow.val_off y) j pi_pos.le).trans ?_
  exact (mul_le_mul u pi_le_four pi_pos.le (by linarith)).trans_eq (by
    rw [unit,unit,pow_add];ring)

omit [NeZero L] in
theorem motion_bound (h : d ≤ 3) (e : ∀ i, |G i| ≤ π) (u : k ≤ unit b)
    (t : Fits b (load q) A n)
    (p : ‖F‖ ≤ Loop.budget d (Loop.bulk (Loop.trim q A)) (780*n)) :
    k*(‖F‖+‖Glow.limitTo (foot A) G‖) ≤ unit n := by
  obtain ⟨r,j,v⟩ := t.2
  rw [trim_mass] at j
  have f := p.trans (budget_bound h (by omega : Loop.bulk (Loop.trim q A) ≤ 2^r) n)
  have a := wet_bound h (by omega : A.card ≤ 2^r) G e
  have l := unit_plus f a (r:=9*r+n/8+34) (by omega) (by omega)
  refine (mul_le_mul u l (by positivity) (unit_pos _).le).trans ?_
  rw [unit_mul];exact unit_ge (by omega)

end Trunk
end HH
