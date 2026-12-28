module

public import Holstein.ChargeProbe

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow Macro

variable {d m L K : ℕ} [NeZero m] [NeZero L] {β t μ : ℝ}

def dropPair (m K : ℕ) (i : Box d L) :=
  (2*size (Fin m))⁻¹ • ∑ a : Site (Fin m),
    loc (I:=Index d m L) (a.1,i,a.2) (pairOp K)

def transferPair (m K : ℕ) (i j : Box d L) := (dropPair m K i)ᵀ * dropPair m K j

def paired (m : ℕ) [NeZero m] (t β μ : ℝ) (i j : Box d L) (K : ℕ) :=
  let A := HH.ham K (wire d m L) t μ
  (∑ x, ∑ y, kernel A β x y * transferPair m K i j x y) / Macro.part A β

def pairing (m : ℕ) [NeZero m] (t β μ : ℝ) (i j : Box d L) :=
  limUnder atTop (paired m t β μ i j)

theorem paired_hot (i j : Box d L) {U : Op (Basis (Index d m L) K)}
    (u : Frame (wire d m L) t U) (β μ : ℝ) :
    paired m t β μ i j K = Heat.average (HH.ham K (wire d m L) t μ) U β (fun x =>
      (dropPair m K i *ᵥ U x) ⬝ᵥ (dropPair m K j *ᵥ U x)) := by
  have s := u.eigen μ
  rw [paired]
  rw [show Macro.part (HH.ham K (wire d m L) t μ) β = Heat.Z _ U β from
    Z_eq (ham_sym ..) (complete (ham_sym ..)) s β,div_eq_iff (Z_pos ..).ne',normalize_trace,
    Macro.kernel_mix (ham_sym ..) s]
  change hs _ (transferPair m K i j) = _
  rw [hs_mix]
  simp only [transferPair,ev_mul,transpose_transpose]

end Z8
end HH
