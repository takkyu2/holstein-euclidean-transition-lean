module

public import Holstein.Ridgeline

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model


variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {r : ℕ → ℝ} {B γ : ℝ}

theorem Ridge.offset {p : ℝ → ℝ} {y γ r : ℝ} (h : Ridge p B y γ r) (a : ℝ) :
    Ridge (fun x => p x + a) B y γ r := by
  intro x u
  rw [add_sub_add_right_eq_sub]
  exact h x u

theorem ridge_limit (b : 0 ≤ B) (u : ∀ x ∈ zone B, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (t : Tendsto r atTop (𝓝 0)) (h : ∀ n, ∃ y ∈ middle B, Ridge (f n) B y γ (r n)) :
    ∃ y ∈ middle B, Ridge g B y γ 0 := by
  choose y p q using h
  obtain ⟨a,j,φ,k,l⟩ := isCompact_Icc.tendsto_subseq p
  have e := k.tendsto_atTop
  have m : a ∈ zone B := by
    unfold rangeField at j
    unfold zone rangeField
    constructor <;> linarith [j.1,j.2]
  have v := (u _ m).comp e
  have d := t.comp e
  have w : Tendsto (fun n => max (a-y (φ n)) 0) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_const_nhds (x:=a)).sub l).max
      (tendsto_const_nhds (x:=(0:ℝ)))
  have z : Tendsto (fun n => γ*|a-y (φ n)| + r (φ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((tendsto_const_nhds (x:=a)).sub l).abs.const_mul γ).add d
  have i : Tendsto (fun n => f (φ n) (y (φ n))) atTop (𝓝 (g a)) := by
    suffices Tendsto (fun n => f (φ n) (y (φ n))) atTop (𝓝 ((g a - 0) - 0)) by simpa
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ((v.sub w).sub z)
      (by have u' := (v.sub w).add z; rw [add_zero,← sub_zero (g a-0)] at u'; exact u') ?_ ?_
    · intro n
      dsimp
      linarith only [(abs_le.mp (q (φ n) a m)).2]
    · intro n
      dsimp
      linarith only [(abs_le.mp (q (φ n) a m)).1]
  refine ⟨a,j,fun x hx => ?_⟩
  have s := (tendsto_const_nhds (x:=x)).sub l
  exact le_of_tendsto_of_tendsto'
    (((((u _ hx).comp e).sub i).sub (s.max tendsto_const_nhds)).abs)
    ((s.abs.const_mul γ).add d) fun n => q (φ n) x hx

end Model

end Wall
end HH
