module

public import Holstein.WaveDominated

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {U V : E → ℝ} {d v w x : E} {a b : ℝ}

def line (U : E → ℝ) (x d : E) (t : ℝ) := U (x+t • d)
def Lines (U : E → ℝ) := ∀ x d, Continuous (line U x d)
def chord (U : E → ℝ) (x v : E) := U (x+v) + U (x-v) - 2 * U x
def lower (U : E → ℝ) (v : E) (a : ℝ) := ∀ x, a ≤ chord U x v
def upper (U : E → ℝ) (v : E) (a : ℝ) := ∀ x, chord U x v ≤ a

def Sweep (d : E) (U : E → ℝ) (x : E) := free (line U x d)
def Good (d : E) (U : E → ℝ) := ∀ x, Valid (line U x d)
def Firm (U : E → ℝ) (d : E) (a : ℝ) := ∀ t : ℝ, lower U (t • d) (a*t^2)

theorem chord_line (U : E → ℝ) (x d : E) (s t : ℝ) :
    chord U (x+((s+t)/2) • d) (((s-t)/2) • d) =
      line U x d s + line U x d t - 2 * line U x d ((s+t)/2) := by
  rw [chord,add_assoc,← add_smul,show (s+t)/2+(s-t)/2=s by ring,
    add_sub_assoc x,← sub_smul,show (s+t)/2-(s-t)/2=t by ring];rfl

theorem Firm.bowl (r : Firm U d a) (x) : Bowl a (line U x d) := by
  intro s t
  rw [← chord_line]
  apply r

theorem Firm.good (r : Firm U d a) (y : 0 < a) (l : Lines U) : Good d U :=
  fun x => valid y (l _ _) (r.bowl x)

theorem slide (U : E → ℝ) (v : E) (s : ℝ) (x) :
    Sweep v U (x+s • v) = Sweep v U x := by
  have e (t : ℝ) : line U (x+s • v) v t = line U x v (t+s) := by
    simp only [line,add_smul];rw [add_assoc,add_comm (s • v)]
  simp only [Sweep,free,mass,boltz,e]
  rw [integral_add_right_eq_self (fun u => exp (-line U x v u)) s]

end Wave
end HH
