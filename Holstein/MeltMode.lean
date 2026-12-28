module

public import Holstein.SeaProduct
public import Holstein.SeaFubini
public import Holstein.SeaLift

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
variable {τ k x y z : ℝ}

inductive Mode
  | dry
  | wet
  | hole
  | fixed
  deriving DecidableEq

open Mode

def choose (r : Mode) (y : ℝ) :=
  match r with
  | wet | hole => y
  | dry | fixed => 0

def shade (r : Mode) (b : Bool) (y : ℝ) := if b then -choose r y else choose r y

def mark (τ : ℝ) (r : Mode) (y : ℝ) : ℝ≥0∞ :=
  if r=wet then ENNReal.ofReal (2*π*Arc.tail τ y) else 1

def quad (τ x : ℝ) := Arc.strength τ/2*x^2

def extra (τ : ℝ) (r : Mode) (x : ℝ) :=
  match r with
  | dry | wet => Arc.rem τ x
  | hole | fixed => 0

def well (τ : ℝ) (r : Mode) (x : ℝ) :=
  (if r=dry then Arc.solid τ x else quad τ x) + extra τ r x

def line (τ : ℝ) (r : Mode) (x y : ℝ) (b : Bool) :=
  Rail.pos (-(well τ r x - Arc.strength τ*(shade r b y*x) + quad τ (shade r b y)))

def sample (τ : ℝ) (r : Mode) (x y : ℝ) :=
  mark τ r y * ∑' b : Bool, ∑' n : ℤ, line τ r (x-Arc.step n) y b

def mixed (τ : ℝ) (r : Mode) (x : ℝ) := ∫⁻ y in Arc.band, sample τ r x y

theorem choose_cont (r : Mode) : Continuous (choose r) := by
  unfold choose
  cases r <;> fun_prop

theorem tail_meas (τ : ℝ) : Measurable (Arc.tail τ) := by
  unfold Arc.tail
  exact Measurable.ite measurableSet_Icc measurable_const
    (((continuous_const.mul Arc.G_cont).rexp.div_const _).measurable)

theorem mark_meas (τ : ℝ) (r : Mode) : Measurable (mark τ r) := by
  unfold mark
  by_cases e : r=wet
  · simp only [ite_eq_left e]
    exact (measurable_const.mul (tail_meas τ)).ennreal_ofReal
  simp only [ite_eq_right e]
  exact measurable_const

theorem well_cont (h : 0 < τ) (r : Mode) : Continuous (well τ r) := by
  have a := Arc.solid_cont h
  have b := Arc.correct_cont h
  unfold well quad extra Arc.rem
  cases r <;> simp <;> fun_prop

end Melt
end HH
