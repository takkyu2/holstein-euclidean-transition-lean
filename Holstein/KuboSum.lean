module

public import Holstein.KuboGain

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {A B : Op (Ion K)} {x y : Site X} {e : Edge X} {b : Bool}

variable {I : Type} [Fintype I] {F P : Op I}

def whole (X : Type) [Fintype X] [DecidableEq X] (A : Op (Ion K)) :=
  ∑ x : Site X, loc x A

def reaction (F P : Op I) := br Pᵀ (br F P)

theorem br_sub (B C A : Op I) : br A (B-C) = br A B - br A C := by
  simp only [br,sub_mul,mul_sub]
  abel

theorem comm_bound {c a : ℝ} (h : Bnd F c) (z : Bnd P a) :
    Bnd (br F P) (c*a+a*c) := (h.mul z).sub (z.mul h)

theorem total_T (X : Type) [Fintype X] [DecidableEq X] (A : Op (Ion K)) :
    (whole X A)ᵀ = whole X Aᵀ := by simp only [whole,transpose_sum,loc_T]

theorem total_br (X : Type) [Fintype X] [DecidableEq X] (A B : Op (Ion K)) :
    br (whole X A) (whole X B) = whole X (br A B) := by
  rw [whole,whole,whole,br_sumL]
  refine sum_congr rfl fun x _ => ?_
  rw [br_sumR,sum_eq_single x]
  · rw [br,br,Osc.site_sub,loc_mul,loc_mul]
  · intro y _ h
    rw [br,loc_comm h.symm,sub_self]
  exact fun h => (h (mem_univ _)).elim

theorem total_diag (X : Type) [Fintype X] [DecidableEq X] (f : Ion K → ℝ) :
    whole X (diagonal f) = diagonal fun s => ∑ x, f (s x) := by
  ext i j
  by_cases a : i = j <;> simp [whole,loc_diag,Matrix.sum_apply,a]

theorem reaction_br (X : Type) [Fintype X] [DecidableEq X] (A B : Op (Ion K)) :
    reaction (whole X A) (whole X B) = whole X (reaction A B) := by
  rw [reaction,total_T,total_br,total_br,reaction]

theorem local_reaction (h : Fᵀ = F) (P : Op I) :
    reaction F P = Pᵀ * br F P + (P * br F Pᵀ)ᵀ := by
  simp only [reaction,br,transpose_mul,transpose_sub,transpose_transpose,h]
  rw [← neg_sub (F * P) (P * F),neg_mul,← sub_eq_add_neg]

theorem whole_bound {c : ℝ} (q : Bnd A c) (X : Type) [Fintype X] [DecidableEq X] :
    Bnd (whole X A) (vol X * c) := by
  have y := Bnd.sum (s:=univ) (fun x : Site X => fun _ => q.loc' x)
  rw [sum_const_univ,size_sites] at y
  exact y

theorem both_gain (x : Site X) (u : Vec (Basis X K)) :
    ev u (loc x (reaction (diagonal atom) (pairOp K))) ≤
      12*mass u + 4*mass (loc x (Osc.ladder K) *ᵥ u) := by
  rw [local_reaction (diagonal_transpose _),loc_add,ev_add,← loc_T,ev_T]
  have z := site_gain false x u
  change ev u (loc x ((pairOp K)ᵀᵀ * br (diagonal atom) (pairOp K)ᵀ)) ≤ _ at z
  rw [transpose_transpose] at z
  have q := site_gain true x u
  change ev u (loc x ((pairOp K)ᵀ * br (diagonal atom) (pairOp K))) ≤ _ at q
  linarith only [z,q]

theorem total_gain (u : Vec (Basis X K)) :
    ev u (reaction (diagonal energy) (whole X (pairOp K))) ≤
      12*vol X*mass u + 4*cost u := by
  have e : diagonal (energy : Basis X K → ℝ) = whole X (diagonal atom) :=
    (total_diag X atom).symm
  rw [e,reaction_br,whole,ev_sum]
  refine (sum_le_sum fun x _ => both_gain x u).trans ?_
  rw [sum_add_distrib,sum_const_univ,size_sites,← mul_sum]
  have p := Osc.all_mass false u
  simp only [Bool.false_eq_true,ite_false,mul_zero,zero_mul,add_zero,smul_mulVec,mass_scale,
    sign_sq,one_mul] at p
  change (∑ x : Site X, mass (loc x (Osc.ladder K) *ᵥ u)) ≤ cost u at p
  unfold vol
  linarith only [p]

end Kubo
end HH
