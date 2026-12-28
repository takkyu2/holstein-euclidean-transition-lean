module

public import Holstein.QuantumCell
public import Holstein.ScaleZ
public import Holstein.OnLink

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Layer

open Matrix Heat Flow Macro

variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    {A U : Op I}

def inside (b : B) (A : Op I) : Op (B → I) :=
  embed (fun i => i b) (fun i a => Function.update i b a) A

def array (B : Type) [Fintype B] [DecidableEq B] (A : Op I) := ∑ b : B, inside b A

def many (B : Type) [Fintype B] [DecidableEq B] (U : Op I) : Op (B → I) :=
  of fun i => pureVec fun x => U (i x)

theorem orth (B : Type) [Fintype B] [DecidableEq B] (h : Ortho U) : Ortho (many B U) := by
  intro i j
  change pureVec (fun x => U (i x)) ⬝ᵥ pureVec (fun x => U (j x)) = _
  rw [pure_dot]
  split_ifs with p
  · subst j
    exact prod_eq_one fun _ _ => by rw [h,ite_eq_left rfl]
  obtain ⟨x,g⟩ := Function.ne_iff.mp p
  exact prod_eq_zero (mem_univ x) (by rw [h,ite_eq_right g])

theorem acts (u : Resolves A U) (i : B → I) (b : B) :
    inside b A *ᵥ many B U i = ev (U (i b)) A • many B U i := by
  let f := fun b => U (i b)
  change inside b A *ᵥ pureVec f = ev (f b) A • pureVec f
  funext s
  rw [inside,(place_law b).app,Pi.smul_apply,smul_eq_mul,pure_at f b s,← mul_assoc]
  have h : ev (f b) A * f b (s b) = (A *ᵥ f b) (s b) := (congrFun (u.2 (i b)) _).symm
  rw [h]
  simp only [mulVec,dotProduct,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [pure_at _ b,Function.update_self,mul_assoc]
  have e : (∏ y ∈ univ.erase b, f y (Function.update s b j y)) =
      ∏ y ∈ univ.erase b, f y (s y) :=
    prod_congr rfl fun y hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]
  rw [e]

theorem sum_acts (u : Resolves A U) (i : B → I) :
    array B A *ᵥ many B U i = (∑ b, ev (U (i b)) A) • many B U i := by
  rw [array,sum_mulVec,Finset.sum_smul]
  exact sum_congr rfl fun b _ => acts u i b

omit [Fintype I] in
theorem array_T (B : Type) [Fintype B] [DecidableEq B] (a : Aᵀ = A) :
    (array B A)ᵀ = array B A := by
  rw [array,transpose_sum]
  exact sum_congr rfl fun b _ => ((place_law b).trans A).trans (by rw [a];rfl)

theorem log_array (B : Type) [Fintype B] [DecidableEq B] (a : Aᵀ = A) (β : ℝ) :
    logZ (array B A) β = size B * logZ A β := by
  have u := complete a
  have l := orth B u.1
  have r := resolves_of_eigs l _ (sum_acts u)
  have g (i : B → I) : ev (many B (frame A) i) (array B A) =
      ∑ b, ev (frame A (i b)) A := by
    rw [ev,sum_acts u,dotProduct_smul,← mass_dot,l.mass_eq,smul_eq_mul,mul_one]
  have e : Z (array B A) (many B (frame A)) β = Z A (frame A) β ^ Fintype.card B := by
    simp only [Z,weight,g,Finset.mul_sum,Real.exp_sum]
    rw [← Fintype.prod_sum (κ:=fun _ : B => I) (fun _ i => exp (-β*ev (frame A i) A)),
      prod_const,card_univ]
  rw [value (array_T B a) r,e,Real.log_pow]
  rfl

end Layer
end HH
