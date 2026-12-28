module

public import Holstein.AtomicKernel

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {x y : Site X} {s r u v : Bool} {σ τ : Spins X}

def stringOp (K : ℕ) (x : Site X) : Op (Basis X K) :=
  diagonal fun z => prefixSign x (labels z)

def enter (K : ℕ) (x : Site X) (s u : Bool) :=
  loc x (ionize K s u) * stringOp K x

theorem string_bound (K : ℕ) (x : Site X) : Bnd (stringOp K x) 1 := by
  apply Bnd.diag zero_le_one
  intro z
  simp [prefixSign,Finset.abs_prod,apply_ite abs]

theorem bound_enter (K : ℕ) (x : Site X) (s u : Bool) : Bnd (enter K x s u) 1 := by
  simpa only [enter,mul_one] using ((ionize_bound K s u).loc' x).mul (string_bound K x)

theorem commutes (x : Site X) (A : Op (Ion K)) :
    stringOp K x * loc x A = loc x A * stringOp K x := by
  ext p q
  rw [stringOp,diagonal_mul,mul_diagonal]
  by_cases h : Function.update p x (q x) = q
  · have e : prefixSign x (labels p) = prefixSign x (labels q) := by
      refine prod_congr rfl fun i _ => ?_
      by_cases b : i = x
      · simp [b]
      · simp [labels,(same_off_site ..).mp h i b]
    rw [e,mul_comm]
  · simp [loc,embed,h]

theorem dressed_entry (K : ℕ) (x : Site X) (u : Bool) :
    dressed K (fermion x u) = (enter K x false u)ᵀ + sign u • enter K x true (!u) := by
  have g : dressed K (fermion x u) = dressed K (loc x (annihilator u)) * stringOp K x := by
    ext p q
    simp only [dressed,fermion,stringOp,of_apply,mul_diagonal]
    ring
  have c (A : Op (Ion K)) (a : ℝ) : loc x (a • A) = a • loc x A := by
    ext i j
    simp only [loc,embed,of_apply,Matrix.smul_apply,smul_eq_mul]
    split <;> simp
  have t : (stringOp K x)ᵀ = stringOp K x := diagonal_transpose _
  rw [g,dressed_loc,electron_single,loc_add,c,Matrix.add_mul,Matrix.smul_mul,enter,enter,
    transpose_mul,t,loc_T,commutes]

def incoming (x : Site X) (s u : Bool) : COp (Infinity X) :=
  of fun a b => if Function.update a x (b x) = b then
    ((unitM (true,u) (false,s) (a x).1 (b x).1 * shift s (b x).2 (a x).2 *
      prefixSign x (fun y => (b y).1) : ℝ) : ℂ) else 0

theorem enter_matrix (K : ℕ) (x : Site X) (s u : Bool) :
    (incoming x s u).submatrix number number = complexify (enter K x s u) := by
  ext a b
  have e : Function.update (number a) x (number b x) = number (Function.update a x (b x)) := by
    funext i
    by_cases h : i = x <;> simp [number,h]
  simp only [submatrix_apply,incoming,of_apply,e,number_inj.eq_iff,complexify,map_apply,
    enter,stringOp,mul_diagonal,loc,embed,ionize,tensor,disp]
  split
  · rfl
  · simp

end EndTrace
end HH
