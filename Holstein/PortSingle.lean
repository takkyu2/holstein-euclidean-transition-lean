module

public import Holstein.PortBook

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {ρ₀ : Option Bool} {c H x y r U k : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}


def face (mode : Option Bool) (a : Color) :=
  match mode with
  | none => a
  | some true => sc
  | some false => if a = cm then cm else cp

def partMask (w : ℝ) (a : Color) (p : Cell.Spin) : ℝ :=
  (1+(if a = cm then -sectionZ w p else sectionZ w p))/4

theorem part_bound (w : ℝ) (a : Color) (p : Cell.Spin) : |partMask w a p| ≤ 1 := by
  have t : |sectionZ w p| ≤ 2 :=
    abs_le.mpr ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩
  rw [abs_le] at t
  rw [partMask,abs_le]
  split <;> constructor <;> linarith

theorem part_ok (w : ℝ) (a : Color) : Masked (partMask w a) :=
  fun _ _ => part_bound w a _

theorem part_cont (w : ℝ) (a : Color) : Continuous (partMask w a) := by
  unfold partMask sectionZ clipZ
  split <;> fun_prop

theorem singles (v : 3/4 ≤ wc x y) (a : Color) (b : Bool)
    (s : Cell.Spin) (g : Cell.Spin → ℝ) (u : Point → ℝ) :
    pureValue x y s b (fun z => chargeRead (fun p => g p * partMask (wc x y) a p) z * u z) =
      1/4 * chargeRead g (Phase.tip x y s (face (some b) a)) * u (Phase.tip x y s (face (some b) a)) := by
  have q : (x-y)/2 ≠ 0 := by unfold wc at v;linarith
  have d : (y-x)/2 = -((x-y)/2) := by ring
  cases b <;> cases a <;> norm_num [chargeRead,partMask,sectionZ,clipZ,pureValue,symmTest,
    face,Phase.tip,poleP,poleM,Cell.pole,plane,wc,d,neg_div,div_self q] <;> ring_nf <;> simp

end Port
end HH
