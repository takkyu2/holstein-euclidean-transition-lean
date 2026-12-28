module

public import Holstein.BandData

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
    {L : Layer I Y} {D t b : ℝ}

variable (p : Gap L D)
include p

theorem ground_zero (v : Vec Y) : diagonal L.E *ᵥ spread L.e v = 0 := by
  funext i
  rw [mulVec_diagonal,Pi.zero_apply]
  by_cases j : i ∈ Set.range L.e
  · obtain ⟨u,rfl⟩ := j
    rw [p.zero,zero_mul]
  rw [spread_off v j,mul_zero]

theorem ground_T (v : Vec Y) : (L.T *ᵥ spread L.e v) ∘ L.e = 0 := by
  rw [spread_mul L.e.injective (A:=0) p.forbid,zero_mulVec]

omit [Fintype Y] in
theorem excite_zero (v : Vec Y) (u : Y) : excite L v (L.e u) = 0 := by
  rw [excite,resol,mulVec_diagonal,p.zero,_root_.inv_zero,zero_mul]

theorem excited (v : Vec Y) : diagonal L.E *ᵥ excite L v = L.T *ᵥ spread L.e v := by
  funext i
  by_cases h : i ∈ Set.range L.e
  · obtain ⟨u,rfl⟩ := h
    rw [mulVec_diagonal,p.zero,zero_mul]
    exact (congrFun (ground_T p v) u).symm
  have n : L.E i ≠ 0 := by linarith [p.high i h]
  rw [mulVec_diagonal,excite,resol,mulVec_diagonal,← mul_assoc,mul_inv_cancel₀ n,one_mul]

theorem excite_bound (v : Vec Y) :
    mass (excite L v) ≤ 4*D^2*mass v := by
  have a := (Bnd.mul (resol_bnd p) p.hops).sq (spread L.e v)
  rw [← mulVec_mulVec,spread_mass L.e.injective] at a
  exact a.trans_eq (by ring)

theorem heat_bound (v : Vec Y) :
    ev (excite L v) (diagonal L.E) ≤ 2*D^2*mass v := by
  have a := (resol_bnd p).expect (L.T *ᵥ spread L.e v)
  have b := p.hops.sq (spread L.e v)
  rw [spread_mass L.e.injective] at b
  rw [ev,excited p,dotProduct_comm]
  exact (le_abs_self _).trans (a.trans ((mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)))

theorem reduced (v : Vec Y) : ev v (effective L) =
    -ev (excite L v) (diagonal L.E) - ev (spread L.e v) (diagonal L.Q) := by
  have n (u : Vec I) (A : Op I) : ev u (-A) = -ev u A := by rw [ev,neg_mulVec,dotProduct_neg]; rfl
  rw [← spread_ev L.e.injective (A:=effective L) (B:=-(L.T * (resol L * L.T))-diagonal L.Q)
    (fun _ _ => rfl),ev_sub,n,ev_mul,p.symm,← mulVec_mulVec,ev,ev,excited p,
    dotProduct_comm (excite L v)]
  rfl

end Schur
end HH
