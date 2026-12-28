module

public import Holstein.WaveQuad

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}

def loss (l : List E) (k a : ℝ) (U V W Z : E → ℝ) (x : E) :=
  4*k * (a - (reduce l U x + reduce l Z x - (reduce l V x + reduce l W x)))

theorem Quad.loss_le (p : Quad I k s t U V W Z) (g : space l ≤ I) (b : basis l)
    (e : ∀ x, a ≤ U x + Z x - (V x + W x)) (x : E) :
    loss l k a U V W Z x ≤ (s+t)^2 := by
  have y := ((p.b.blend_of p.c).law g b).1
  have j := transmit (p.a.law g b).1 (p.d.law g b).1 y
    (fun z u h => p.pair e z u (g h)) x
  have f := transmit_upper (p.b.law g b).1 (p.c.law g b).1 y (a:=0)
    (fun z => by rw [blend];linarith) x
  rw [loss,mul_comm,← le_div_iff₀ (by linarith only [p.a.pos] : 0 < 4*k)]
  linarith only [j,f]

def costs (I : Submodule ℝ E) (k : ℝ) (l : List E) (x : E) (s t m : ℝ) :=
  ∃ U V W Z a, Quad I k s t U V W Z ∧ (∀ y, a ≤ U y + Z y - (V y + W y)) ∧
    m = loss l k a U V W Z x

theorem quad_balance (k : ℝ) (g : space l ≤ I) (b : basis l) (x : E) :
    Balance (costs I k l x) := by
  constructor
  · rintro _ _ _ ⟨U,V,W,Z,a,p,h,rfl⟩
    refine ⟨U,W,V,Z,a,p.flip,fun y => ?_,?_⟩
    · rw [add_comm (W y)];apply h
    simp only [loss,add_comm (reduce l V x)]
  · rintro _ _ _ ⟨U,V,W,Z,a,p,h,rfl⟩
    refine ⟨_,_,⟨_,_,_,_,a/2,p.one,?_,rfl⟩,⟨_,_,_,_,a/2,p.two,?_,rfl⟩,?_⟩
    · intro y
      unfold blend;linarith only [h y]
    · intro y
      unfold blend;linarith only [h y]
    exact le_of_eq (by unfold loss;ring)
  rintro _ _ _ ⟨U,V,W,Z,a,p,h,rfl⟩
  exact p.loss_le g b h x

end Wave
end HH
