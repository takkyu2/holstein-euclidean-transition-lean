module

public import Holstein.RidgeLimit
public import Holstein.CubicMotion

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model


open Phase

theorem Cubic.limit {T : Type} [Fintype T] [Nonempty T] {d : ℕ}
    {B B₁ δ ε : ℝ} {g : ℝ → ℝ}
    (m : 2 ≤ d) (v : d ≤ 3)
    (F : ∀ n : ℕ, ℝ → Model (Z8.Box d (n+3)) (Color × T))
    (h : ∀ n, Cubic (F n) B B₁ δ ε) (a : ℕ → ℝ)
    (u : ∀ x ∈ zone B, Tendsto (fun n => (F n x).pressure + a n) atTop (𝓝 (g x))) :
    ∃ y ∈ middle B, Ridge g B y (ε+δ) 0 := by
  have t : Tendsto (fun n : ℕ => allowance (Color × T) B₁ / (↑(n+3:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  refine ridge_limit (f:=fun n x => (F n x).pressure + a n)
    (h 0).field.base.nn u t fun n => ?_
  obtain ⟨y,s,j⟩ := (h n).point m v
  exact ⟨y,s,j.offset (a n)⟩

end Model

end Wall
end HH
