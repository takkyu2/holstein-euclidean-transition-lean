module

public import Holstein.OnLink

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro


open EndTrace
variable {X : Type} [Fintype X] [DecidableEq X]


def group (X : Type) [Fintype X] [DecidableEq X] (b : Bool) (A : Op Bool) :=
  (size X)⁻¹ • ∑ x : X, loc (b,x) A

theorem group_expect (X : Type) [Fintype X] [DecidableEq X] (b : Bool) (A : Op Bool) :
    group X b A = univ.expect (fun x => loc (b,x) A) := by
  ext i j
  simp [group,size,Finset.expect,Matrix.smul_apply,NNRat.smul_def]

theorem group_T (X : Type) [Fintype X] [DecidableEq X] (b : Bool) (A : Op Bool) :
    (group X b A)ᵀ = group X b Aᵀ := by simp only [group,transpose_smul,transpose_sum,loc_T]

theorem group_bound (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (a : Bool) {A : Op Bool} {C : ℝ} (v : Bnd A C) : Bnd (group X a A) C := by
  have k := Bnd.sum (s:=univ) (g:=fun _ : X => C) (fun i _ => v.loc' (a,i))
  refine (k.smul _).mono ?_
  rw [sum_const,nsmul_eq_mul,card_univ,← size,abs_of_pos (inv_pos.mpr (size_pos X)),
    inv_mul_cancel_left₀ (size_pos _).ne']

theorem axial_sum (X : Type) [Fintype X] [DecidableEq X] :
    ∑ e : Edge X, (loc (left e) zOp + loc (right e) zOp) =
      size X • diagonal axial := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.add_apply,zOp,loc_diag,diagonal_apply,Matrix.smul_apply,
    smul_eq_mul]
  by_cases h : i=j
  · simp only [h,↓reduceIte,Fintype.sum_prod_type,left,right,axial,Fintype.sum_bool,
      sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,size,← Finset.mul_sum]
    ring
  simp [h]

theorem links (X : Type) [Fintype X] [DecidableEq X] (h : ℝ) :
    completeCell X (size X * J * h) = ∑ e, link e h := by
  simp only [completeCell,Flow.spin,one_pow,one_smul,link,sum_sub_distrib,sum_neg_distrib,
    ← Finset.smul_sum,axial_sum,smul_smul]
  rw [show J*h*size X = size X*J*h by ring]

theorem local_sum {e : Edge X} {M : Op (Spins X)} (q : Local e M) (b : Bool) (A : Op Bool) :
    br M (group X b A) = (size X)⁻¹ • br M (loc (b,tip b e) A) := by
  rw [group,br_smulR,br_sumR,sum_eq_single (tip b e)]
  · exact fun x _ hx => sub_eq_zero.mpr (q _ _ hx _).eq
  · simp

theorem local_swapped {e : Edge X} {M : Op (Spins X)} (q : Local e M)
    (b : Bool) (A : Op Bool) :
    br (group X b A) M = (size X)⁻¹ • br (loc (b,tip b e) A) M := by
  rw [group,br_smulL,br_sumL,sum_eq_single (tip b e)]
  · exact fun x _ hx => sub_eq_zero.mpr (q _ _ hx _).eq.symm
  · simp

end Transport
end HH
