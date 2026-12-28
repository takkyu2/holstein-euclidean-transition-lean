module

public import Holstein.LoopPin
public import Holstein.SpreadDual
public import Holstein.TrunkRemove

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

def wind (L : ℕ) (w : Fin d → ℤ) :=
  Loop.pack (Loop.steady L (Arc.step ∘ w))

omit [NeZero L] in
theorem wind_val (L : ℕ) (w : Fin d → ℤ) (x i) :
    wind L w (x,i) = Arc.step (w i)/L := rfl

omit [NeZero L] in
@[simp] theorem wind_zero (d L : ℕ) : wind L (0 : Fin d → ℤ) = 0 := by
  ext ⟨x,i⟩
  simp [wind_val,Arc.step]

omit [NeZero L] in
theorem wind_sub (L : ℕ) (w z : Fin d → ℤ) :
    wind L (w-z) = wind L w - wind L z := by
  ext ⟨x,i⟩
  simp [wind_val,Arc.step,sub_div,sub_mul]

theorem wind_fixed (L : ℕ) [NeZero L] (w : Fin d → ℤ) :
    cut (flat univ) (wind L w) = wind L w := by
  apply cut_eq
  rw [Submodule.mem_orthogonal']
  rintro F ⟨f,h⟩
  have e : F = grad f := by ext i;exact h i (mem_univ _)
  rw [e,Spread.parts]
  simp [Glow.div,wind_val]

theorem wind_curl (w : Fin d → ℤ) (x : Sites d L) (i j) :
    Glow.curl (wind L w) x i j = 0 := by
  simp only [Glow.curl,wind_val]
  ring

theorem wind_seam (L : ℕ) [NeZero L] (w : Fin d → ℤ) :
    ∃ f : Sites d L → ℝ, Loop.lift (Loop.seam L w) = wind L w + grad f := by
  obtain ⟨f,h⟩ := Loop.seam_to_steady (L:=L) (Arc.step ∘ w)
  refine ⟨f,?_⟩
  ext ⟨x,i⟩
  have g := congrFun (congrFun h i) x
  rw [PiLp.add_apply,grad_eval,wind_val,Loop.lift_val]
  simp only [Loop.seam,Pi.add_apply,Loop.steady,Loop.Gd,Loop.D,Function.comp_apply,
    Arc.step] at g ⊢
  rw [← g]
  split <;> simp

end Rail
end HH
