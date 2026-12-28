module

public import Holstein.WaveBlend
public import Holstein.WaveBalance

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}

structure Quad (I : Submodule ℝ E) (k s t : ℝ) (U V W Z : E → ℝ) : Prop where
  a : Stiff I k U
  b : Stiff I k V
  c : Stiff I k W
  d : Stiff I k Z
  top : Lip I U V s
  bottom : Lip I W Z s
  left : Lip I U W t
  right : Lip I V Z t

variable (p : Quad I k s t U V W Z)
include p

theorem Quad.flip : Quad I k t s U W V Z :=
  ⟨p.a,p.c,p.b,p.d,p.left,p.right,p.top,p.bottom⟩

theorem Quad.reverse : Quad I k s t V U Z W :=
  ⟨p.b,p.a,p.d,p.c,p.top.symm,p.bottom.symm,p.right,p.left⟩

theorem Quad.one : Quad I k (s/2) t U (blend U V) W (blend W Z) :=
  ⟨p.a,p.a.blend_of p.b,p.c,p.c.blend_of p.d,p.top.first,p.bottom.first,p.left,
    p.left.along p.right⟩

theorem Quad.two : Quad I k (s/2) t (blend U V) V (blend W Z) Z :=
  ⟨p.a.blend_of p.b,p.b,p.c.blend_of p.d,p.d,p.top.last,p.bottom.last,
    p.left.along p.right,p.right⟩

theorem Quad.pair (e : ∀ x, a ≤ U x + Z x - (V x + W x))
    (x : E) (u : E) (h : u ∈ I) :
    a - (s+t)^2/(4*k) ≤ U (x+u) + Z (x-u) - 2 * blend V W x := by
  have j := abs_le.mp ((p.top.trans p.right) x (-u) (I.neg_mem h))
  simp only [norm_neg,← sub_eq_add_neg] at j
  have b : (s+t)*‖u‖ - k*‖u‖^2 ≤ (s+t)^2/(4*k) := by
    rw [le_div_iff₀ (by linarith only [p.a.pos])]
    nlinarith only [sq_nonneg (s+t-2*k*‖u‖)]
  have m := p.a.bond _ h x
  unfold chord at m
  unfold blend
  linarith only [b,m,j.1,e x]

end Wave
end HH
