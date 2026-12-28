module

public import Holstein.WavePerp
public import Holstein.WaveReduce

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}

structure Stiff (I : Submodule ℝ E) (k : ℝ) (U : E → ℝ) : Prop where
  regular : Lines U
  pos : 0 < k
  bond : ∀ v ∈ I, lower U v (k * ‖v‖^2)
  margin : ∀ v, ∃ C : ℝ, ∀ s : ℝ, |s| ≤ 1 → ∀ z ∈ I, lower U (s • v + z) (-C)

variable (h : Stiff I k U)

include h

theorem Stiff.after (p : space l ≤ I) (q : allowed l U)
    (y : d ∈ I) : Firm (reduce l U) d (k * ‖cut (space l) d‖^2) := by
  intro s
  refine descend q fun u g x => le_trans ?_ (h.bond _
    (I.add_mem (I.smul_mem s y) (p g)) x)
  have e := cut_min (space l) (s • d) g
  rw [cut_smul,norm_smul,Real.norm_eq_abs] at e
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2) h.pos.le
  rw [mul_pow,sq_abs] at a
  linarith only [a]

omit [FiniteDimensional ℝ E] in
theorem Stiff.room (p : space (d::l) ≤ I) (q : allowed l U) :
    Room (reduce l U) d := by
  intro v
  obtain ⟨C,u⟩ := h.margin v
  refine ⟨C,fun s r t => descend q fun z w => ?_⟩
  rw [add_assoc]
  exact u s r _ (p (space_iff.mpr ⟨t,z,w,rfl⟩))

theorem Stiff.law (p : space l ≤ I) (q : basis l) :
    allowed l U ∧ Lines (reduce l U) := by
  induction l with
  | nil => exact ⟨trivial,h.regular⟩
  | cons d l ih =>
    rw [basis] at q
    have y := (tail d l).trans p
    obtain ⟨j,r⟩ := ih y q.2
    have a := h.after y j (p (head d l))
    have z := mul_pos h.pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (cut_ne q.1)))
    exact ⟨⟨a.good z r,j⟩,smooth r a z (h.room p j)⟩

end Wave
end HH
