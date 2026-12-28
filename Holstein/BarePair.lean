module

public import Holstein.Unilateral

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment

variable {X : Type} [Fintype X] [DecidableEq X]

variable {i j k : Infinity X} {D : Op (Infinity X)} {K : ℕ}

def quantum (R : ℝ) := exp (-2)*R/2
def bareMean (X : Type) [Fintype X] [DecidableEq X] :=
  (2*size X)⁻¹ • ∑ x : Site X, pairFull x
def dividePair (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) :=
  (quantum R)⁻¹ • bareMean X
def bareBand (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (k : ℤ) :=
  let A := fullPower (dividePair X R) k.natAbs
  if 0 < k then Aᵀ else A

theorem witness_pair {R : ℝ} (h : dividePair X R i j ≠ 0) :
    ∃ x, pairFull x i j ≠ 0 := by
  simp only [dividePair,bareMean,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply] at h
  obtain ⟨x,_,t⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  exact ⟨x,t⟩

theorem divide_lower (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) : Lowering (dividePair X R) := by
  intro i j h
  obtain ⟨x,t⟩ := witness_pair h
  exact bare_lowers x i j t

theorem cut_mean (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :
    sectionOp (bareMean X) K =
      (2*size X)⁻¹ • ∑ x : Site X, loc x (pairOp K) := by
  ext i j
  simp only [bareMean,sectionOp,submatrix_apply,Matrix.smul_apply,Matrix.sum_apply]
  exact congrArg ((2*size X)⁻¹ • ·) (sum_congr rfl fun x _ =>
    congrArg (fun A : Op (Basis X K) => A i j) (pair_section x K))

theorem bare_contraction (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (K : ℕ) :
    Bnd (sectionOp (bareMean X) K) 1 := by
  rw [cut_mean]
  have k := Bnd.sum (s:=univ) (g:=fun _ : Site X => (1:ℝ)) (fun x _ => (pair_bound K).loc' x)
  refine (k.smul _).mono ?_
  have a : 0 < 2*size X := mul_pos (by norm_num) (size_pos X)
  rw [sum_const,nsmul_eq_mul,card_univ,← size,size_sites,mul_one,abs_of_pos (inv_pos.mpr a),
    inv_mul_cancel₀ a.ne']

theorem source_mean (X : Type) [Fintype X] [DecidableEq X] :
    source (bareMean X) = (exp (-2) / 2) • (op X (axis false false) + op X (axis true false)) := by
  have e : source (bareMean X) =
      (2*size X)⁻¹ • ∑ x : Site X, exp (-2) • EndTrace.lower x := by
    ext i j
    simp only [← pair_source,source,sectionOp,submatrix_apply,bareMean,Matrix.smul_apply,
      Matrix.sum_apply]
  rw [e,← Finset.smul_sum,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  change _ = (exp (-2) / 2) • ((size X)⁻¹ • (∑ x : X, EndTrace.lower (false,x)) +
    (size X)⁻¹ • (∑ x : X, EndTrace.lower (true,x)))
  rw [← smul_add,smul_smul,smul_smul,mul_inv]
  congr 1;ring

theorem source_divided (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) :
    source (dividePair X R) = rotate X R false := by
  change (quantum R)⁻¹ • source (bareMean X) = _
  rw [source_mean,smul_smul,rotate,show (quantum R)⁻¹ * (exp (-2) / 2) = R⁻¹ by
    unfold quantum
    rw [div_eq_mul_inv,mul_inv,mul_inv,inv_inv]
    have := exp_pos (-2)
    field_simp]

theorem rotate_T (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) :
    (rotate X R false)ᵀ = rotate X R true := by
  simp [rotate,op,axis,group_T,unitM_T]

theorem source_band (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (k : ℤ) :
    source (bareBand X R k) = band X R k := by
  dsimp only [bareBand,band]
  split
  · next h =>
      change (source (fullPower (dividePair X R) k.natAbs))ᵀ = _
      rw [compress_power (divide_lower X R),source_divided,transpose_pow,rotate_T,decide_eq_true h]
  next h => rw [compress_power (divide_lower X R),source_divided,decide_eq_false h]

end Phase
end HH
