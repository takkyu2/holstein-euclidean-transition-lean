module

public import Holstein.Ridgeline

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model


open Phase
variable {T : Type} [Fintype T] [Nonempty T] {d L : ℕ} [NeZero L]
variable {F : ℝ → Model (Z8.Box d L) (Color × T)} {B B₁ δ ε : ℝ}

structure Cubic (F : ℝ → Model (Z8.Box d L) (Color × T)) (B B₁ δ ε : ℝ) : Prop where
  field : Motion F B δ ε
  dir : ∀ x, (F x).dirs = axes d L
  localBound : ∀ x ∈ zone B, (F x).LocalBound B₁
  walls : ∀ x ∈ zone B, ∃ K R η κ r, (F x).Control K R η r ∧ (F x).Strong K R δ η κ ∧
    12000 ≤ κ ∧ exp (-(κ/2)) ≤ δ

theorem Cubic.point (m : 2 ≤ d) (v : d ≤ 3) (h : Cubic F B B₁ δ ε) :
    ∃ y ∈ middle B, Ridge (fun x => (F x).pressure) B y (ε+δ) (allowance (Color × T) B₁ / L) := by
  obtain ⟨y,j,p⟩ := h.field.intersect
  have u := h.field.core j
  obtain ⟨K,R,η,κ,r,e,b,w,l⟩ := h.walls y u
  obtain ⟨g,s⟩ := (F y).cube_bound (h.dir _) m v e p b w l (h.localBound y u)
    (Classical.arbitrary _)
  exact ⟨y,j,h.field.ridge u p g s⟩

end Model

end Wall
end HH
