module

public import Holstein.LocalTest
public import Holstein.UncutCorner

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

/-- A finite energy block. No particle-number conservation is required. -/
structure Layer (I Y : Type) where
  e : Y ↪ I
  E : I → ℝ
  T : Op I
  Q : I → ℝ

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
    {L : Layer I Y} {D t b : ℝ}

def hamAt (L : Layer I Y) (t : ℝ) : Op I :=
  diagonal L.E - t • L.T - t^2 • diagonal L.Q

def resol (L : Layer I Y) : Op I := diagonal (fun i => (L.E i)⁻¹)

def effective (L : Layer I Y) : Op Y :=
  (-(L.T * (resol L * L.T)) - diagonal L.Q).submatrix L.e L.e

structure Gap (L : Layer I Y) (D : ℝ) : Prop where
  base : 1 ≤ D
  zero : ∀ j, L.E (L.e j) = 0
  high : ∀ i, i ∉ Set.range L.e → 1/2 ≤ L.E i
  forbid : ∀ a b, L.T (L.e a) (L.e b) = 0
  symm : L.Tᵀ = L.T
  hops : Bnd L.T D
  field : Bnd (diagonal L.Q) D

def excite (L : Layer I Y) (v : Vec Y) := resol L *ᵥ (L.T *ᵥ spread L.e v)

def raisedTrial (L : Layer I Y) (t : ℝ) (v : Vec Y) :=
  spread L.e v + t • excite L v

variable (p : Gap L D)
include p

theorem nonneg (i : I) : 0 ≤ L.E i := by
  by_cases h : i ∈ Set.range L.e
  · obtain ⟨j,rfl⟩ := h
    exact (p.zero j).ge
  exact (by norm_num : (0:ℝ) ≤ 1/2).trans (p.high i h)

theorem resol_bnd : Bnd (resol L) 2 := by
  refine Bnd.diag (by norm_num) (fun i => ?_)
  rw [abs_of_nonneg (inv_nonneg.mpr (nonneg p i))]
  by_cases h : i ∈ Set.range L.e
  · obtain ⟨j,rfl⟩ := h
    rw [p.zero,_root_.inv_zero];norm_num
  have t := p.high i h
  exact (inv_le_iff_one_le_mul₀ (by linarith : 0 < L.E i)).mpr (by linarith)

omit [Fintype Y] in
theorem hamAt_T (t : ℝ) : (hamAt L t)ᵀ = hamAt L t := by
  simp only [hamAt,transpose_sub,transpose_smul,diagonal_transpose,p.symm]

omit [Fintype Y] in
theorem effective_T : (effective L)ᵀ = effective L := by
  simp only [effective,transpose_submatrix,transpose_sub,transpose_neg,transpose_mul,
    p.symm,resol,diagonal_transpose,Matrix.mul_assoc]

end Schur
end HH
