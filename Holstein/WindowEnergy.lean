module

public import Holstein.MovingLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

structure Model (V S : Type) where
  dirs : Finset V
  col : S → Phase.Color
  site : (V → S) → ℝ
  cost : S → S → ℝ
  nonneg : ∀ a b, 0 ≤ cost a b

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S)

def dst (e : V × V) := e.1 + e.2
def links := (univ : Finset V) ×ˢ M.dirs
def inner (D : Finset V) := M.links.filter fun e => e.1 ∈ D ∧ dst e ∈ D
def leaves (D : Finset V) := M.links.filter fun e => ¬(e.1 ∈ D ↔ dst e ∈ D)
def area (D : Finset V) : ℝ := (M.leaves D).card

def bodies (D : Finset V) (x : V → S) := ∑ i ∈ D, M.site (shiftSite i x)
def expense (x : V → S) (e : V × V) := M.cost (x e.1) (x (dst e))
def energy (D : Finset V) (x : V → S) :=
  M.bodies D x - ∑ e ∈ M.inner D, M.expense x e

def siteReturn (x : V → S) := M.site x - ∑ j ∈ M.dirs, M.cost (x 0) (x j)

theorem full_inner : M.inner univ = M.links := by simp [inner]

omit [AddCommGroup V] in
theorem outgoing (D : Finset V) :
    D ×ˢ M.dirs = M.links.filter fun e => e.1 ∈ D := by
  ext e; simp [links,and_comm]

omit [Fintype V] [DecidableEq V] in
theorem siteReturn_sum (D : Finset V) (x : V → S) :
    ∑ i ∈ D, M.siteReturn (shiftSite i x) =
      M.bodies D x - ∑ e ∈ D ×ˢ M.dirs, M.expense x e := by
  rw [sum_product]
  simp only [siteReturn,shiftSite,add_zero,sum_sub_distrib,bodies,expense,dst]

theorem full_energy (x : V → S) :
    M.energy univ x = ∑ i, M.siteReturn (shiftSite i x) := by
  rw [M.siteReturn_sum,energy,full_inner]
  rfl

theorem pay_le (D : Finset V) (x : V → S) :
    ∑ i ∈ D, M.siteReturn (shiftSite i x) ≤ M.energy D x := by
  rw [M.siteReturn_sum,energy,M.outgoing]
  refine sub_le_sub_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) _
  · exact fun i h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  · exact fun _ _ _ => M.nonneg ..

variable [Fintype S]
def payoff (D : Finset V) (p : Dist (V → S)) := info p D + p.avg (M.energy D)

def Concentrated (D : Finset V) (a : Phase.Color) (δ : ℝ) (p : Dist (V → S)) :=
  ∀ i ∈ D, p.prob (fun x => M.col (x i) ≠ a) ≤ δ

end Model

end Wall
end HH
