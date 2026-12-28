module

public import Holstein.WaveQuadBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}

theorem Quad.lower (p : Quad I k s t U V W Z) (g : space l ≤ I) (b : basis l)
    (u : 0 ≤ s) (v : 0 ≤ t)
    (e : ∀ x, a ≤ U x + Z x - (V x + W x)) (x : E) :
    a - 5*s*t/(4*k) ≤ reduce l U x + reduce l Z x - (reduce l V x + reduce l W x) := by
  have h := (quad_balance k g b x).price u v (m:=loss l k a U V W Z x) ⟨_,_,_,_,a,p,e,rfl⟩
  unfold loss at h
  rw [mul_comm,← le_div_iff₀ (by linarith only [p.a.pos] : 0 < 4*k)] at h
  linarith only [h]

theorem Quad.mixed (p : Quad I k s t U V W Z) (g : space l ≤ I) (b : basis l)
    (u : 0 ≤ s) (v : 0 ≤ t)
    (e : ∀ x, |U x + Z x - (V x + W x)| ≤ a) (x : E) :
    |reduce l U x + reduce l Z x - (reduce l V x + reduce l W x)| ≤ a + 5*s*t/(4*k) := by
  have h := p.lower g b u v (fun y => (abs_le.mp (e y)).1) x
  have j := p.reverse.lower g b u v (a:=-a) (fun y => by linarith only [(abs_le.mp (e y)).2]) x
  rw [abs_le]
  constructor <;> linarith only [h,j]

end Wave
end HH
