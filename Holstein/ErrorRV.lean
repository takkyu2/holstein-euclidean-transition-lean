module

public import Holstein.CutMeas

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

def pointFactor (p : Point) (d : Bool) (r : Letter × Letter) (u : ℝ) :=
  if d = false ∧ r.1.1 = r.2.1 ∧ r.2.2.2 = r.1.2.2 then
    exp (u/8) * exactAmp r.1.2.1 r.2.2.1 u * symbol (r.1.1,r.1.2.1,r.2.2.1) p else 0

theorem factor_rv (p : Point) (d : Bool) (r : Letter × Letter) :
    Measurable (pointFactor p d r) := by
  unfold pointFactor exactAmp
  split <;> fun_prop

theorem Random.local_rv (u : Random Z) (j : Fin k) (p : Point) (d : Bool) :
    Measurable (fun x => localValue p d (Z x j)) := by
  have e : (fun x => localValue p d (Z x j)) = fun x =>
      pointFactor p d (leftBit (Z x j), rightBit (Z x j)) (Z x j).lag := by
    funext x
    by_cases h : aligned d (Z x j)
    · rw [localValue,ite_eq_left h,pointFactor]
      split
      · rfl
      next v => exact (v h).elim
    rw [localValue,ite_eq_right h,pointFactor]
    split
    · next v => exact (h v).elim
    rfl
  rw [e]
  exact finite_index (U:=fun b x => pointFactor p d b (Z x j).lag)
    ((u.leave j).prodMk (u.arrive j)) (fun b => (factor_rv p d b).comp (u.lag j))

theorem Random.classic_rv (u : Random Z) (x y : ℝ) (s : Cell.Spin) (ρ : Color → ℝ)
    (a : Color) (σ : Kinds k) :
    Measurable (fun t => classic x y s ρ a σ (Z t)) := by
  simp only [factorized]
  exact Complex.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_prod _
    (fun j _ => u.local_rv j _ _)))

theorem mse_rv {I : Type} [Fintype I] {g : Ω → I → ℂ} {h : Ω → ℂ}
    (v : ∀ i, Measurable (fun t => g t i)) (p : Measurable h) :
    Measurable (fun t => mse (g t) (h t)) := by
  simp only [mse,Fintype.expect_eq_sum_div_card]
  exact (Finset.measurable_sum _ (fun i _ => ((v i).sub p).norm.pow_const 2)).div_const _

theorem Random.error_rv (u : Random Z) [NeZero m] (t c h x y : ℝ) (s : Cell.Spin)
    (ρ : Color → ℝ) (a : Color) {d : Ω → Kinds k} (r : Measurable d) :
    Measurable (fun i => Error m t c h x y s ρ a (d i) (Z i)) := by
  refine finite_index (U:=fun σ i => Error m t c h x y s ρ a σ (Z i)) r ?_
  intro σ
  exact mse_rv (u.fullRF t c h s.2 a σ) (u.classic_rv x y s ρ a σ)

theorem Random.middle_rv (u : Random Z) [NeZero m] (hc : 0 < c) (h x y : ℝ) (s : Cell.Spin)
    (ρ : Color → ℝ) (a : Color) {d : Ω → Kinds k} (r : Measurable d) {μ : Measure Ω}
    (v : ∀ᵐ i ∂μ, Fits (Z i) ∧ 0 ≤ adjust (Z i)) :
    AEMeasurable (fun i => Middle m c h x y s ρ a (d i) (Z i)) μ := by
  apply aemeasurable_of_tendsto_metrizable_ae (f:=fun t i =>
    Error m t c h x y s ρ a (d i) (Z i)) (𝓝[>] 0)
    (fun t => (u.error_rv t c h x y s ρ a r).aemeasurable)
  filter_upwards [v] with i e
  exact first_l2 m hc h s.2 a (d i) e.1 e.2 _

end T5
end HH
