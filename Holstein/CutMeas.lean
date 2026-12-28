module

public import Holstein.RandomWord

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω]
variable {m k : ℕ} {h c b R : ℝ}
variable {z : Tape k} {a : Color}
variable {H x y r l : ℝ} {s : Cell.Spin} {f ℓ h₀ : ℕ → ℝ} {ρ : Color → ℝ}
variable {σ : Kinds k}
variable {Z : Ω → Tape k}

open scoped Classical

def gatedCut (t h β : ℝ) (B : Op (Infinity (Fin m))) (σ : Kinds k) (p : Draws m k)
    (K : ℕ) (z : Tape k) :=
  if OpenAt t (endTime β z) (adjust z) (actual β σ p z) then
    (exp (totalOdd z/8):ℂ) * (cutValue t h β B σ p K z /
      (partition (fun _ : Edge (Fin m) => 1) t (t^2*h) (β/t^2):ℂ)) else 0

theorem Random.restricted (u : Random Z) (t h β : ℝ) (B : Op (Infinity (Fin m))) (σ : Kinds k)
    (p : Draws m k) (K : ℕ) :
    Measurable (fun x => gatedCut t h β B σ p K (Z x)) := by
  unfold gatedCut
  exact Measurable.ite (u.active t β σ p) ((Complex.measurable_ofReal.comp
    (u.total.div_const 8).exp).mul ((u.cutRF t h β B σ p K).div_const _)) measurable_const

theorem gate_cut [NeZero m] (t h β R : ℝ) (a : Color) (σ : Kinds k) (p : Draws m k) (z : Tape k) :
    Tendsto (fun K => gatedCut t h β (bareColor (Fin m) R a) σ p K z) atTop
      (𝓝 (gated t h β (endTime β z) (adjust z) (bareColor (Fin m) R a) (actual β σ p z))) := by
  by_cases o : OpenAt t (endTime β z) (adjust z) (actual β σ p z)
  · simp only [gatedCut,gated,ite_eq_left o,rawHH]
    have i : delaysOdd (actual β σ p z) = totalOdd z := by
      rw [actual,delaysOdd,List.map_ofFn];rfl
    rw [i]
    exact ((cut_actual h _ (allowance_pos ..) (color_cap (Fin m) R a) o).div_const _).const_mul _
  simp only [gatedCut,gated,ite_eq_right o]
  exact tendsto_const_nhds

theorem Random.fullRF (u : Random Z) [NeZero m] (t c h R : ℝ) (a : Color) (σ : Kinds k)
    (p : Draws m k) : Measurable (fun x => fullHH m t c h R a σ (Z x) p) := by
  unfold fullHH
  exact measurable_const.mul (measurable_of_tendsto_metrizable
    (u.restricted t (field m h) (scaleB m c) (bareColor (Fin m) R a) σ p)
    (tendsto_pi_nhds.mpr (fun x => gate_cut t (field m h) (scaleB m c) R a σ p (Z x))))

theorem finite_index {F I : Type} [MeasurableSpace F] [MeasurableSpace I] [Fintype I]
    [MeasurableSingletonClass I] {ι : Ω → I} (d : Measurable ι)
    {U : I → Ω → F} (g : ∀ i, Measurable (U i)) :
    Measurable (fun x => U (ι x) x) := by
  intro s hs
  have k : (fun x => U (ι x) x) ⁻¹' s = ⋃ i : I, ι ⁻¹' {i} ∩ U i ⁻¹' s := by
    ext x;simp
  rw [k]
  exact MeasurableSet.iUnion fun i => (d (measurableSet_singleton i)).inter (g i hs)

end T5
end HH
