module

public import Holstein.BorelMatrix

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

def leftBit (v : Visit Unit) := (v.x.1,v.s,v.u)
def rightBit (v : Visit Unit) := (v.y.1,v.r,v.v)

structure Random (Z : Ω → Tape k) : Prop where
  dt : ∀ j, Measurable (fun x => (Z x j).dt)
  loss : ∀ j, Measurable (fun x => (Z x j).loss)
  lag : ∀ j, Measurable (fun x => (Z x j).lag)
  leave : ∀ j, Measurable (fun x => leftBit (Z x j))
  arrive : ∀ j, Measurable (fun x => rightBit (Z x j))

theorem Random.total (u : Random Z) : Measurable (fun x => totalOdd (Z x)) := by
  simp only [totalOdd,Fin.sum_ofFn]
  exact Finset.measurable_sum _ (fun i _ => u.lag i)

theorem Random.lossSum (u : Random Z) : Measurable (fun x => T5.adjust (Z x)) := by
  unfold T5.adjust
  refine u.total.sub ?_
  simp only [totalLoss,Fin.sum_ofFn]
  exact Finset.measurable_sum _ (fun i _ => u.loss i)

theorem Random.finish (u : Random Z) (β : ℝ) : Measurable (fun x => endTime β (Z x)) := by
  simp only [endTime,Moment.rest,spell,List.map_ofFn,Function.comp_def,Fin.sum_ofFn]
  exact measurable_const.mul (measurable_const.sub
    (Finset.measurable_sum _ (fun i _ => u.dt i)))

theorem active_iff (t β : ℝ) (σ : Kinds k) (p : Draws m k) (z : Tape k) :
    OpenAt t (endTime β z) (adjust z) (actual β σ p z) ↔
    (0 < endTime β z / t^2 - adjust z ∧ ∀ j,
      0 < β*(z j).dt/t^2-(z j).loss ∧ 0 < (z j).lag) := by
  constructor
  · intro d
    exact ⟨d.1,fun j => d.2 _ (List.mem_ofFn.mpr ⟨j,rfl⟩)⟩
  rintro ⟨w,d⟩
  refine ⟨w,fun y hy => ?_⟩
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  exact d j

theorem Random.active (u : Random Z) (t β : ℝ) (σ : Kinds k) (p : Draws m k) :
    MeasurableSet {x | OpenAt t (endTime β (Z x)) (adjust (Z x)) (actual β σ p (Z x))} := by
  simp only [active_iff,Set.ofPred_and,Set.ofPred_forall]
  refine (measurableSet_lt measurable_const
    (((u.finish β).div_const _).sub u.lossSum)).inter (MeasurableSet.iInter fun j => ?_)
  exact (measurableSet_lt measurable_const
    (((measurable_const.mul (u.dt j)).div_const _).sub (u.loss j))).inter
    (measurableSet_lt measurable_const (u.lag j))

def placeIn (β : ℝ) (σ : Kinds k) (p : Draws m k) (z : Tape k) (j : Fin k) :=
  label (scaleTime β z j) (p.1 j) (picks σ p j)

theorem Random.leaveRF (u : Random Z) (t β : ℝ) (σ : Kinds k) (p : Draws m k)
    (j : Fin k) (w : Edge (Fin m) → ℝ) (μ : ℝ) (K : ℕ) :
    Entries (fun x => letter w t μ K (realize t (placeIn β σ p (Z x) j).leave)) := by
  refine entries_event (e:=fun x => realize t (placeIn β σ p (Z x) j).leave)
    (s:=false) ?_ (fun _ => rfl) ?_ _
  · exact ((measurable_const.mul (u.dt j)).div_const _).sub (u.loss j)
  exact discrete (u.leave j) (fun v => (incoming (v.1,p.1 j) v.2.1 v.2.2)ᵀ)

theorem Random.arriveRF (u : Random Z) (t β : ℝ) (σ : Kinds k) (p : Draws m k)
    (j : Fin k) (w : Edge (Fin m) → ℝ) (μ : ℝ) (K : ℕ) :
    Entries (fun x => letter w t μ K (realize t (placeIn β σ p (Z x) j).arrive)) := by
  refine entries_event (e:=fun x => realize t (placeIn β σ p (Z x) j).arrive)
    (s:=true) (u.lag j) (fun _ => rfl) ?_ _
  exact discrete (u.arrive j) (fun v => incoming (v.1,picks σ p j) v.2.1 v.2.2)

end T5
end HH
