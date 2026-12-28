module

public import Holstein.BoughExtra

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard
variable {ρ₀ : Option Bool}
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}
variable [Fintype E] {B : Finset V} (x : E → ℝ)

def slot (v : V) := touch g {v} \ touch g A

def step (v : V) (b : Bool) :=
  if b then ∏ i ∈ slot g A v, correction g S z i else 1

def noBoth (R : Finset V) := ∀ i, (g i).1 ∈ R → (g i).2 ∉ R

variable {g} {R T : Finset V}

omit [DecidableEq E] in
theorem noBoth.one (p : noBoth g R) {v w : V} (u : v ∈ R) (b : w ∈ R)
    {i : E} (a : i ∈ touch g {v}) (t : i ∈ touch g {w}) : v = w := by
  simp only [mem_touch,mem_singleton] at a t
  rcases a with a|a <;> rcases t with t|t
  · exact a.symm.trans t
  · exact (p i (a.symm ▸ u) (t.symm ▸ b)).elim
  · exact (p i (t.symm ▸ b) (a.symm ▸ u)).elim
  exact a.symm.trans t

theorem choices (p : noBoth g R) (s : T ⊆ R) (i : E) :
    (∏ v ∈ T, if i ∈ slot g A v then correction g S z i else 1) =
      if i ∈ touch g T \ touch g A then correction g S z i else 1 := by
  have h : i ∈ touch g T \ touch g A ↔ ∃ v ∈ T, i ∈ slot g A v := by
    simp [slot,or_and_right,and_or_left,exists_or]
  split
  · next e =>
    obtain ⟨v,u,a⟩ := h.mp e
    rw [prod_eq_single_of_mem v u,ite_eq_left a]
    intro w b j
    exact ite_eq_right fun r : i ∈ slot g A w => j (p.one (s b) (s u)
      (Finset.mem_sdiff.mp r).1 (Finset.mem_sdiff.mp a).1)
  next e => exact prod_eq_one fun v u => ite_eq_right fun a => e (h.mpr ⟨v,u,a⟩)

end Bough
end HH
