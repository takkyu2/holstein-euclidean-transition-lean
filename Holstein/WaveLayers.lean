module

public import Holstein.WaveHalve

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j : List E}

inductive Layers (U V : E → ℝ) (I : Submodule ℝ E) : ℕ → Submodule ℝ E → List E → Prop
  | nil : Layers U V I 0 I []
  | step {n : ℕ} {J T : Submodule ℝ E} {j l : List E}
      (prior : Layers U V I n J j) (nested : T ≤ J)
      (localize : Screen J T l j U V) : Layers U V I (n+1) T (l++j)

variable {N : ℕ}

omit [FiniteDimensional ℝ E] in
theorem Layers.nested (z : Layers U V I N J l) : J ≤ I := by
  induction z with
  | nil => exact le_rfl
  | step _ g _ ih => exact g.trans ih

theorem fill_nil (k : ℝ) (U : E → ℝ) : fill [] k U = U := by
  funext x
  have z := inside (space ([] : List E)) x
  change (space ([] : List E)).starProjection x ∈ (⊥ : Submodule ℝ E) at z
  rw [Submodule.mem_bot] at z
  rw [fill,reduce,z,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]

theorem Layers.estimate (z : Layers U V I N J l)
    (p : Profile I k m P U) (q : Profile I k m P V)
    (g : space l ≤ J) (b : basis l)
    (u : 0 ≤ s) (y : 0 < m) (r : 16*m ≤ k)
    (c : Lip I U V s) :
    Lip J (fill l k U) (fill l k V) (s/(2:ℝ)^N) := by
  induction z with
  | nil => simpa [fill_nil] using c
  | @step n J T j l prior nested h ih =>
    have a := ih (((other_end _ _).trans g).trans nested) (extend_basis b)
    rw [show s/(2:ℝ)^(n+1) = (s/(2:ℝ)^n)/2 by rw [pow_succ];ring]
    exact halve (p.restrict prior.nested) (q.restrict prior.nested) nested g b
      (by positivity) y r a h

end Wave
end HH
