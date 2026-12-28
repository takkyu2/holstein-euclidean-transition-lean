module

public import Holstein.SideGram

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

def diff (X : Type) [Fintype X] [DecidableEq X] (e : Bool) :=
  transverse X false e - transverse X true e
def misfit (p : Point) := ((p.1.2 - p.2.2)/2)^2

theorem square_ev (X : Type) [Fintype X] [DecidableEq X] (e : Bool) (v : Vec (Double X)) :
    ev v (see ((diff X e)ᵀ * diff X e)) =
      (∑ i, (sqAmp e i.1 + sqAmp e i.2) * v i^2) -
        2 * ev v (Macro.bridge X) / size X ^ 2 := by
  let a := transverse X false e
  let b := transverse X true e
  have k : (diff X e)ᵀ * diff X e =
      aᵀ*a + bᵀ*b - ((bᵀ*a)ᵀ + bᵀ*a) := by
    change (a-b)ᵀ * (a-b) = _
    rw [transpose_sub,sub_mul,mul_sub,mul_sub,transpose_mul,transpose_transpose];abel
  rw [k,see_sub,see_add,see_add,see_T,ev_sub,ev_add,ev_add,ev_T]
  unfold a b
  rw [see_sq,see_sq,see_mix,ev_smul,ev_diag,ev_diag]
  simp only [add_mul,sum_add_distrib,pick,Bool.false_eq_true,↓reduceIte]
  cases e <;> simp only [Bool.false_eq_true,↓reduceIte,ev_T] <;> ring

theorem pointwise_cap [Nonempty X] (e : Bool) (i : Double X) :
    sqAmp e i.1 + sqAmp e i.2 ≤ cap i / size X^2 / 2 + misfit (point i) + 2 / size X := by
  have a := (abs_le.mp (amp_bound e i.1)).2
  have b := (abs_le.mp (amp_bound e i.2)).2
  have k : cap i / size X ^ 2 / 2 + misfit (point i) =
      ((bloch i.1).2/2)^2 + ((bloch i.2).2/2)^2 + loss X/2 := by
    have p := size_pos X
    simp only [cap,point,misfit,bloch]
    field_simp
    ring
  rw [k,show (2:ℝ) / size X = 1/size X + 1/size X by ring]
  have d : 0 ≤ loss X := by have := size_pos X;unfold loss;positivity
  linarith

theorem single_var [Nonempty X] (e : Bool) (v : Vec (Double X)) (hv : mass v = 1) :
    ev v (see ((diff X e)ᵀ * diff X e)) ≤
      slack v / 2 + (∑ i, misfit (point i) * v i^2) + 2/size X := by
  have k := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_right
      (pointwise_cap (X:=X) e i) (sq_nonneg (v i)))
  have u : ∑ i, v i^2 = 1 := hv
  simp only [add_mul,sum_add_distrib,← Finset.mul_sum,u,mul_one] at k
  simp only [div_mul_eq_mul_div,← Finset.sum_div] at k
  rw [square_ev,slack]
  simp only [add_mul,sum_add_distrib]
  exact (sub_le_sub_right k _).trans_eq (by ring)

theorem variance_estimate (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (c h : ℝ) (e : Bool) :
    reading X c h ((diff X e)ᵀ * diff X e) ≤
      Macro.gibbs (X:=X) c h slack / 2 + observe X c h misfit + 2/size X := by
  rw [read_space,observe,← grid_avg]
  unfold Macro.gibbs
  have k := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (single_var (X:=X) e (vec h i) (vec_mass ..)) (occ_pos c h i).le
  simpa only [mul_add,sum_add_distrib,← Finset.sum_mul,occ_sum,one_mul,
    ← mul_div_assoc,← Finset.sum_div] using k

end Moment
end HH
