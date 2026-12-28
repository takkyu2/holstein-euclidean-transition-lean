module

public import Holstein.Divide

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {δ η K R w : ℝ} {p q : Dist (V → S)}

open scoped Classical

variable {f : V → V} {o : V} {labels : V → Phase.Color}

variable {r : Equiv.Perm S} {κ : ℝ}

def Balanced (δ w : ℝ) := ∀ b, (∃ p, M.Maximizer b δ p) ∧ M.price b δ = w

def Strong (K R δ η κ : ℝ) :=
  ∀ s t, M.col s ≠ M.col t →
    tax K R δ η (M.col s) + tax K R δ η (M.col t) + κ ≤ M.cost s t

def Painted (f : V → V) (labels : V → Phase.Color) (x : V → S) :=
  ∀ e ∈ M.seam f,
    M.col (x e.1) = labels (f e.1) ∧ M.col (x (dst e)) = labels (f (dst e)) ∧
    M.col (x e.1) ≠ M.col (x (dst e))

omit [Fintype S] in
theorem painted_cost (s : M.Strong K R δ η κ) {x : V → S} (l : M.Painted f labels x) :
    (∑ i, tax K R δ η (labels i) * M.area (patch f i)) + (M.seam f).card * κ ≤
      ∑ e ∈ M.seam f, M.expense x e := by
  rw [M.stitch f (fun i => tax K R δ η (labels i)),← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun e g => ?_
  obtain ⟨a,b,q⟩ := l e g
  rw [← a,← b]
  exact s _ _ q

theorem charge_inside (h : M.Control K R η r) (w' : M.Balanced δ w) (p : Dist (V → S))
    (u : ∀ i, i ≠ o → M.Concentrated (patch f i) (labels i) δ p) :
    ∑ i, M.payoff (patch f i) p ≤
      M.payoff (patch f o) p + ((outside f o).card:ℝ) * w +
      (∑ i ∈ univ.erase o, tax K R δ η (labels i) * M.area (patch f i)) := by
  rw [← add_sum_erase _ _ (mem_univ o),add_assoc,← inside_card f o,
    Finset.sum_mul,← sum_add_distrib]
  apply add_le_add le_rfl
  refine sum_le_sum fun i hi => ?_
  obtain ⟨⟨q,g⟩,v⟩ := w' (labels i)
  rw [← v]
  exact M.region_upper h g (u i (mem_erase.mp hi).1)

end Model

end Wall
end HH
