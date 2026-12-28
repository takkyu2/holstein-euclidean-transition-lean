module

public import Holstein.SprigPad

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sprig

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join Period Bend
variable {ρ₀ : Option Bool}
variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (g : E → V × V) (q : E → ℂ) (z : V → Sew.Tag)

theorem hermitian (A : E → ℝ) (o : Layout (Atom V S.m)) :
    (Bend.matrix S g (fun i => (A i:ℂ)) o)ᴴ =
      Bend.matrix S g (fun i => (A i:ℂ)) o := by
  have h := congrArg Matrix.transpose (Bend.inverse S g (fun i => (A i:ℂ)) o)
  rw [transpose_transpose] at h
  refine Eq.trans ?_ h
  ext i j
  simp only [conjTranspose_apply,transpose_apply,Complex.star_def,Bend.matrix,Matrix.add_apply,
    Matrix.smul_apply,Bend.sumHop,Bend.channel,Bend.changeHop,Matrix.sum_apply,
    complexify,map_apply,Bend.pulse,Complex.real_smul,map_add,map_sum,map_mul,
    smul_eq_mul,Complex.conj_ofReal,map_sub,← Complex.exp_conj,map_div₀,
    map_neg,Complex.conj_I,map_one,Pi.neg_apply]
  simp only [map_ofNat,mul_neg,neg_neg,neg_mul]

theorem real {v : ℝ} (a : Marks.RealTilt v z) (A : E → ℝ) :
    conj (Bend.entry S g (fun i => (A i:ℂ)) z) =
      Bend.entry S g (fun i => (A i:ℂ)) z := by
  let H := Bend.matrix S g (fun i => (A i:ℂ)) (seq _)
  have t : (NormedSpace.exp H)ᴴ = NormedSpace.exp H := by
    rw [← Matrix.exp_conjTranspose,show Hᴴ = H from hermitian S g A _]
  have h (i j) : conj (NormedSpace.exp H i j) = NormedSpace.exp H j i := by
    simpa only [conjTranspose_apply,Complex.star_def] using congrArg (fun B => B j i) t
  simp only [Bend.entry,trace,diag_apply,Matrix.mul_apply,map_sum,map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Marks.adjoint _ _ _ _ a,h]
  by_cases b : NormedSpace.exp H j i = 0
  · rw [b,mul_zero,mul_zero]
  rw [Bend.conserved S g _ _ b,sub_self,Marks.character,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,one_mul]

end Sprig
end HH
