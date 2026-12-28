module

public import Holstein.SeaChart

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sea

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}

abbrev ZeroPins (d L : ℕ) [NeZero L] := Pins (roots (0 : Sites d L))
abbrev ClassOf (q : Loop.Tile d L ℤ) :=
  {u : Loop.Chain d L ℤ // Loop.C u = q}

theorem zero_pinned (f : ZeroPins d L) : f.val 0 = 0 := f.property 0 (by simp)

def chart (h : Loop.C u = q) (p : (Fin d → ℤ) × ZeroPins d L) : ClassOf q :=
  ⟨u + Loop.seam L p.1 + Loop.Gd p.2.val,by
    rw [Loop.C_add,Loop.C_add,Loop.C_grad,Loop.seam_closed,h,add_zero,add_zero]⟩

theorem chart_bij (h : Loop.C u = q) : Function.Bijective (chart h) := by
  constructor
  · rintro ⟨w,f⟩ ⟨z,g⟩ t
    have a : u + Loop.seam L w + Loop.Gd f.val = u + Loop.seam L z + Loop.Gd g.val :=
      congrArg Subtype.val t
    rw [add_assoc,add_assoc,add_right_inj] at a
    have e := Loop.unique a ((zero_pinned f).trans (zero_pinned g).symm)
    exact Prod.ext e.1 (Subtype.ext e.2)
  intro v
  obtain ⟨f,g,t⟩ := Loop.split (v.property.trans h.symm) 0
  have i : ∀ x ∉ roots (0 : Sites d L), f x = 0 := by
    intro x e
    simp at e
    exact e ▸ g
  exact ⟨(Loop.period (v.val-u),⟨f,i⟩),Subtype.ext t.symm⟩

theorem chart_sum (h : Loop.C u = q) (f : Loop.Chain d L ℤ → ℝ≥0∞) :
    (∑' v : ClassOf q, f v.val) =
      ∑' w : Fin d → ℤ, ∑' g : ZeroPins d L, f (u+Loop.seam L w+Loop.Gd g.val) := by
  rw [← (Equiv.ofBijective (chart h) (chart_bij h)).tsum_eq,tsum_prod']
  rfl

end Sea
end HH
