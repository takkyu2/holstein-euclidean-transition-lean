module

public import Holstein.BundleReal
public import Holstein.EdgeLaw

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


/-- An edge between two cells. True denotes ordinary hopping and false
denotes a reflected pair of identical ports. -/
structure Arc (V : Type) where
  src : V
  dst : V
  diff : src ≠ dst
  direct : Bool
  amp : ℝ

def partner (e : Arc V) (z : Letter) : Letter :=
  (chip e.direct z.1,chip e.direct z.2.1,chip e.direct z.2.2)
def command (e : Arc V) (z : Letter) (v : V) : Option Letter :=
  if e.src = v then some z else if e.dst = v then some (partner e z) else none

def factor (e : Arc V) (z : Letter) :=
  2 * e.amp^2 * (if z.2.1 = z.2.2 then Δ else 1)
def dual (e : Arc V) (z : Letter) (j : Fin m) :=
  Bundle.slot e.src (Port.unit z j) * Bundle.slot e.dst (Port.unit (partner e z) j)

def reward (m : ℕ) (e : Arc V) : Op (Bundle.Box V m) :=
  ∑ z : Letter, (J * factor e z) • ∑ j : Fin m, dual e z j

omit [Fintype V] in
theorem form_slot (e : Arc V) (z : Letter) (j : Fin m) (v : V) :
    event (command e z v) j =
      (if e.src = v then complexify (Port.unit z j) else 1) *
      (if e.dst = v then complexify (Port.unit (partner e z) j) else 1) := by
  by_cases i : e.src = v
  · subst v;simp [command,e.diff.symm,event]
  by_cases h : e.dst = v
  · simp [command,i,h,event]
  simp [command,i,h,event]

theorem command_value (e : Arc V) (z : Letter) (j : Fin m) :
    pack (fun v => event (command e z v) j) = complexify (dual e z j) := by
  rw [dual,cMul,slot_real,slot_real]
  simp only [Bundle.slot,pack_mul,form_slot]

theorem signal_edge (e : Arc V) (z : Letter) :
    ∏ v, Bundle.value D (a v) (θ v) (command e z v) =
    signal D (a e.src) (θ e.src) z * signal D (a e.dst) (θ e.dst) (partner e z) := by
  have h (v : V) : Bundle.value D (a v) (θ v) (command e z v) =
      (if e.src = v then signal D (a v) (θ v) z else 1) *
      (if e.dst = v then signal D (a v) (θ v) (partner e z) else 1) := by
    by_cases i : e.src = v
    · subst v;simp [command,e.diff.symm,Bundle.value]
    by_cases j : e.dst = v
    · simp [command,i,j,Bundle.value]
    simp [command,i,j,Bundle.value]
  simp only [h,prod_mul_distrib,prod_ite_eq,mem_univ,↓reduceIte]

end Relay
end HH
