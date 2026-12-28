module

public import Holstein.SchurOrder

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
    {L : Layer I Y} {D t b : ℝ}


variable [DecidableEq Y] {A V : Op Y}

def remVec (L : Layer I Y) (u : Vec I) := u - spread L.e (u ∘ L.e)

omit [Fintype I] [Fintype Y] [DecidableEq I] [DecidableEq Y] in
theorem rem_low (L : Layer I Y) (v : Vec I) : remVec L v ∘ L.e = 0 := by
  funext j
  simp only [Function.comp_apply,remVec,Pi.sub_apply,spread_on L.e.injective,Pi.zero_apply,
    sub_self]

theorem major (a : Aᵀ = A) (p : Resolves A V) (L : Layer I Y)
    {u : Vec I} (q : mass u = 1) (b t : ℝ) :
    exp (-b*ev (u ∘ L.e) A + (-(b/t))*ev (remVec L u) (diagonal L.E)) ≤
      (∑ j, (V j ⬝ᵥ (u ∘ L.e))^2 * weight A V b j) +
      ∑ i, (remVec L u i)^2 * exp (-(b/t)*L.E i) := by
  let P : Y ⊕ I → ℝ := Sum.elim (fun j => (V j ⬝ᵥ (u ∘ L.e))^2)
    (fun i => (remVec L u i)^2)
  let F : Y ⊕ I → ℝ := Sum.elim (fun j => -b * ev (V j) A) (fun i => -(b/t)*L.E i)
  have h : ∑ i, P i = 1 := by
    rw [Fintype.sum_sum_type]
    change (∑ j, (V j ⬝ᵥ (u ∘ L.e))^2) + mass (remVec L u) = 1
    rw [p.1.parseval,remVec,mass_out L.e.injective,q]
    ring
  have e : (∑ i, P i * F i) =
      -b*ev (u ∘ L.e) A + (-(b/t))*ev (remVec L u) (diagonal L.E) := by
    rw [Fintype.sum_sum_type,← p.expect a,ev_diag,Finset.mul_sum,Finset.mul_sum]
    apply congrArg₂ (· + ·) <;> refine sum_congr rfl fun i _ => ?_ <;>
      simp only [P,F,Sum.elim_inl,Sum.elim_inr] <;> ring
  refine (jensen_exp (fun j => ?_) h F e).trans_eq ?_
  · cases j <;> exact sq_nonneg _
  · rw [Fintype.sum_sum_type];rfl

theorem low_sum {U : Op I} (p : Ortho U) (L : Layer I Y)
    (w : Y → ℝ) (v : Ortho V) :
    ∑ i, ∑ j, (V j ⬝ᵥ (U i ∘ L.e))^2 * w j = ∑ j, w j := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [← spread_dot L.e.injective, dotProduct_comm (spread L.e (V j))]
  rw [← Finset.sum_mul,p.parseval,spread_mass L.e.injective,v.mass_eq,one_mul]

end Schur
end HH
