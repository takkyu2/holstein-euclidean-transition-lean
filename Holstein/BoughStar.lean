module

public import Holstein.BoughLocal
public import Holstein.ShardCut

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
variable {M : Net V} {R C : Finset V} {i j : E} {x y : V}

def adjacentTo (x y : V) (i : E) :=
  (g i).1 = x ∧ (g i).2 = y ∨ (g i).1 = y ∧ (g i).2 = x

open scoped Classical in
def offset (F : E → ℝ) (x y : V) :=
  if h : ∃ i, adjacentTo g x y i then
    let i := Classical.choose h
    if (g i).1 = x then F i else -F i
  else 0

variable {g}
omit [DecidableEq V] [DecidableEq E] in
theorem unique (n : Neat g) (a : adjacentTo g x y i) (b : adjacentTo g x y j) : i = j := by
  apply n.unique <;> rcases a with ⟨c,t⟩|⟨c,t⟩ <;> rcases b with ⟨u,v⟩|⟨u,v⟩ <;>
    rw [u,v] <;> tauto

omit [DecidableEq E] in
theorem off (n : Neat g) (F : E → ℝ) (x : V) : offset g F x x = 0 := by
  have a : ¬ ∃ i, adjacentTo g x x i := by
    rintro ⟨i,h⟩
    rcases h with ⟨p,q⟩|⟨p,q⟩ <;> exact n.apart i (p.trans q.symm)
  rw [offset,dite_eq_right a]

omit [DecidableEq E] in
theorem on (n : Neat g) (F : E → ℝ) (h : adjacentTo g x y i) :
    offset g F x y = if (g i).1 = x then F i else -F i := by
  have p : ∃ i, adjacentTo g x y i := ⟨_,h⟩
  rw [offset,dite_eq_left p]
  simp only [unique n (Classical.choose_spec p) h]

omit [DecidableEq E] in
theorem star (n : Neat g) (p : Fold.Spaced M R) (a : (g i).2 ∈ M.stars (g i).1)
    (h : (g i).1 ∈ R ∨ (g i).2 ∈ R) (F : E → ℝ) :
    let v := fun z => offset g F z (boss M R z)
    v (g i).1 - v (g i).2 = F i := by
  dsimp only
  rcases h with r|r
  · rw [assign M R p r (M.center _),assign M R p r a,off n,
      on n F (show adjacentTo g (g i).2 (g i).1 i from Or.inr ⟨rfl,rfl⟩),
      ite_eq_right (n.apart i),zero_sub,neg_neg]
  rw [assign M R p r (M.center _),assign M R p r (M.sym a),off n,
    on n F (show adjacentTo g (g i).1 (g i).2 i from Or.inl ⟨rfl,rfl⟩),
    ite_eq_left rfl,sub_zero]

end Bough
end HH
