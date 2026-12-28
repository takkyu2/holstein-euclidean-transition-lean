module

public import Holstein.RelayArc

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Relay

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {m : ℕ}
    (D : Book ρ₀) (a : V → Color) (θ : V → ℝ)


def rates (D : Book ρ₀) (g : E → Arc V) (z : E × Letter) : ℂ :=
  (D.c * factor (g z.1) z.2 : ℝ)
def assign (g : E → Arc V) (z : E × Letter) := command (g z.1) z.2

def reference (V : Type) [Fintype V] [DecidableEq V] (D : Book ρ₀) (m : ℕ) :=
  ∑ v : V, Bundle.slot v (cell (Fin m) (D.h m))

def reduced (m : ℕ) (D : Book ρ₀) (g : E → Arc V) :=
  reference V D m - ∑ j, reward m (g j)

theorem background (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) :
    Bundle.drift V D m = (-spinBeta (Fin m) D.c) • complexify (reference V D m) := by
  simp only [Bundle.drift,Bundle.parallel,reference,sum_real,slot_real,Finset.smul_sum,Bundle.basic,slot_smul]

omit [Fintype V] [DecidableEq V] in
theorem rate (m : ℕ) [NeZero m] (e : Arc V) (v : Letter) :
    D.c * factor e v = spinBeta (Fin m) D.c * (J * factor e v) * m := by
  have j := J_pos
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [spinBeta,size,Fintype.card_fin]
  field_simp

theorem between (m : ℕ) [NeZero m] (g : E → Arc V) :
    sparse m (rates D g) (assign g) =
      spinBeta (Fin m) D.c • complexify (∑ j, reward m (g j)) := by
  rw [sparse,Fintype.sum_prod_type,sum_real,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [reward,sum_real,Finset.smul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [rates,assign,command_value]
  exact of_average _ _ _ (rate D m (g i) z) _

theorem generator (m : ℕ) [NeZero m] (g : E → Arc V) :
    (-spinBeta (Fin m) D.c) • complexify (reduced m D g) =
     Bundle.drift V D m + sparse m (rates D g) (assign g) := by
  rw [reduced,complex_sub,smul_sub,background,between]
  simp only [neg_smul,sub_neg_eq_add]

end Relay
end HH
