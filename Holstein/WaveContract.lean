module

public import Holstein.WaveReunite

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}

theorem cut_mem (g : J ≤ I) (h : v ∈ I) : cut J v ∈ I :=
  I.sub_mem h (g (inside _ _))

omit [FiniteDimensional ℝ E] in
theorem Lip.restrict (p : Lip I U V s) (g : J ≤ I) : Lip J U V s :=
  fun x v h => p x v (g h)

theorem fill_change (U V : E → ℝ) (l : List E) (k : ℝ) (x v : E) :
    fill l k V (x+v)-fill l k U (x+v)-(fill l k V x-fill l k U x) =
    reduce l V (x+cut (space l) v)-reduce l U (x+cut (space l) v)-(reduce l V x-reduce l U x) := by
  have e (W : E → ℝ) : reduce l W (x+cut (space l) v) = reduce l W (x+v) := by
    rw [cut,← add_sub_assoc,sub_eq_add_neg,slides _ ((space l).neg_mem (inside _ v))]
  simp only [fill,e]
  ring

theorem contract (p : Profile I k m P U) (q : Profile I k m P V) (g : space l ≤ I)
    (b : basis l) (u : 0 ≤ s) (y : 0 < m) (r : 16*m ≤ k)
    (c : Lip I U V s)
    (e : ∀ v ∈ I, v ∈ (space l)ᗮ →
      ∀ x, |U x + shift v V x - (V x + shift v U x)| ≤ s*‖v‖/4) :
    Lip I (fill l k U) (fill l k V) (s/2) := by
  intro x v h
  rw [fill_change]
  have a := cut_orth (space l) v
  have t := cut_mem g h
  exact (shrink (p.rigid g) (q.rigid g) b u y (by linarith only [r]) g a t
    p.round_of q.round_of (c.restrict g) (e _ t a) x).trans
    (mul_le_mul_of_nonneg_left (shrink_cut _ _) (by positivity))

end Wave
end HH
