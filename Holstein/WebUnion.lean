module

public import Holstein.WebDraw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Web

open Phase

open scoped Classical
variable {I V : Type} {R : I → Finset V} {A B C : Finset I} {i j k : V} {a : I}
variable [Fintype I] {cost : I → ℝ}

variable {J : Type} [Fintype J] {S : J → Finset V}
    {fee : J → ℝ} {price : I → ℝ} {other : J → ℝ} {f : V → ℝ}

def Margin (R : I → Finset V) (cost price : I → ℝ) :=
  ∀ i, (∑ a ∈ touch R i, cost a * exp (price a)) ≤ 1/2000

theorem Margin.reserve (w : Margin R cost price) : Reserve R cost price :=
  fun i => (w i).trans (by norm_num)

theorem glue (w : Margin R cost price) (u : Margin S fee other) :
    Reserve (Sum.elim R S) (Sum.elim cost fee) (Sum.elim price other) := by
  intro i
  have t : touch (Sum.elim R S) i = (touch R i).disjSum (touch S i) := by
    ext a
    cases a <;> simp [on_touch]
  rw [t,sum_disjSum]
  exact (add_le_add (w i) (u i)).trans (by norm_num)

omit [Fintype I] [Fintype J] in
theorem Pays.both (w : Pays R f price) (u : Pays S f other) :
    Pays (Sum.elim R S) f (Sum.elim price other) := by
  intro a
  cases a with
  | inl a => exact w a
  | inr a => exact u a

end Wall.Web
end HH
