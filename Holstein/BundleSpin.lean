module

public import Holstein.BundlePulse

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] {m k : ℕ}
    (D : Book ρ₀) (a : V → Color) (u : V → ℂ) (θ : V → ℝ)
    (w : P → ℂ) (F : P → V → Letter)


abbrev Box (V : Type) (m : ℕ) := V → Spins (Fin m)

def basic (D : Book ρ₀) (m : ℕ) :=
  (-spinBeta (Fin m) D.c) • complexify (cell (Fin m) (D.h m))

def drift (V : Type) [Fintype V] [DecidableEq V] (D : Book ρ₀) (m : ℕ) :=
  parallel (fun _ : V => basic D m)

def probes (m : ℕ) (D : Book ρ₀) (a : V → Color) (u : V → ℂ) (θ : V → ℝ) :=
  pack (fun v => Port.probe m D (a v) (u v) (θ v))

def stamp (F : P → V → Letter) (p : P) (x : Fin m) :=
  pack (fun v => complexify (Port.unit (F p v) x))

def interaction (m : ℕ) (w : P → ℂ) (F : P → V → Letter) : COp (Box V m) :=
  pulse w (stamp F)

theorem field_step (m : ℕ) (t : ℝ) :
    Mesh.run (basic D m) t = complexify (pause m D.c (D.h m) t) := by
  rw [Mesh.run,basic,smul_smul,mul_neg,mul_comm t]
  exact Product.spectral_heat (spin_sym ..) _

theorem flow_step (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (t : ℝ) :
    Mesh.run (drift V D m) t =
      pack (fun _ : V => complexify (pause m D.c (D.h m) t)) := by
  simp only [drift,pack_run,field_step]

theorem complex_list {I : Type} [Fintype I] [DecidableEq I] (f : Fin k → Op I) :
    (List.ofFn fun i => complexify (f i)).prod = complexify (List.ofFn f).prod := by
  induction k with
  | zero => simp only [List.ofFn_zero,List.prod_nil,cIdentity]
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons,cMul,ih (fun j => f j.succ)]

omit [Fintype P] in
theorem visits_label (t : Fin k → ℝ) (p : Fin k → P) (x : Fin k → Fin m) :
    visits (drift V D m) (stamp F) t p x =
      pack (fun v => complexify (forward D.c (D.h m) t (fun i => F (p i) v) x)) := by
  simp only [visits,flow_step,stamp,pack_mul,pack_list,← cMul,complex_list,forward]

end Bundle
end HH
