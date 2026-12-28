module

public import Holstein.KuboSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {A B : Op (Ion K)} {x y : Site X} {e : Edge X} {b : Bool}

open Function
variable {s r : Basis X K} {V : Op (Duo K)}

theorem pair_parity (h : loc x (sitePair b K) s r ≠ 0) (z : Site X) :
    (s z).1.1 = (r z).1.1 := by
  simp only [loc,embed,of_apply] at h
  split at h
  next q =>
    by_cases i : z = x
    · subst z
      rw [site_entry] at h
      split at h
      · next a => rw [a.1,a.2]
      exact (h rfl).elim
    rw [(update_of_ne i ..).symm.trans (congrFun q z)]
  exact (h rfl).elim

theorem pair_string (x : Site X) (e : Edge X) (b : Bool) (K : ℕ) :
    loc x (sitePair b K) * diagonal (HH.string e) =
      diagonal (HH.string e) * loc x (sitePair b K) := by
  ext s r
  rw [diagonal_mul,mul_diagonal]
  by_cases q : loc x (sitePair b K) s r = 0
  · simp [q]
  simp only [HH.string,pair_parity q,mul_comm]

theorem remote (z : Off x e) (A : Op (Ion K)) (V : Op (Duo K)) :
    loc x A * bond e V = bond e V * loc x A := by
  apply (place_law (U:=Ion K) x).prod_app (bond_law _ e) _ _ _ A V
  · exact fun _ _ => put_off z _ _
  · intro i a
    simp only [view,update_of_ne z.1.symm,update_of_ne z.2.symm]
  intro i a b
  rw [put,put,update_comm z.1,update_comm z.2]

theorem remote_JW (z : Off x e) (b : Bool) (V : Op (Duo K)) :
    loc x (sitePair b K) * JW e V = JW e V * loc x (sitePair b K) := by
  rw [JW,← Matrix.mul_assoc,pair_string,Matrix.mul_assoc,remote z,Matrix.mul_assoc]

def ends (e : Edge X) (A : Op (Ion K)) := loc (left e) A + loc (right e) A

theorem remote_ends (z : Off x e) (A B : Op (Ion K)) :
    loc x A * ends e B = ends e B * loc x A := by
  rw [ends,mul_add,add_mul,loc_comm z.1,loc_comm z.2]

theorem only_ends (e : Edge X) (A : Op (Ion K)) (F : Op (Basis X K))
    (w : ∀ x, Off x e → loc x A * F = F * loc x A) :
    br (whole X A) F = br (ends e A) F := by
  rw [whole,br_sumL]
  have z := lr e e
  have u : ({left e,right e} : Finset (Site X)) ⊆ univ := subset_univ _
  rw [← sum_subset u]
  · rw [sum_pair z,ends,br,br,br,add_mul,mul_add]
    abel
  intro i _ j
  have a : Off i e := by simpa [Off] using j
  rw [br,w i a,sub_self]

theorem edge_reaction (e : Edge X) (V : Op (Duo K)) :
    reaction (JW e V) (whole X (pairOp K)) = reaction (JW e V) (ends e (pairOp K)) := by
  have u : br (JW e V) (whole X (pairOp K)) = br (JW e V) (ends e (pairOp K)) := by
    have h := only_ends e (pairOp K) (JW e V) (fun _ z => remote_JW z true V)
    unfold br at h ⊢
    exact (neg_sub _ _).symm.trans ((congrArg Neg.neg h).trans (neg_sub _ _))
  have v : (ends e (pairOp K))ᵀ = ends e (pairOp K)ᵀ := by simp [ends,loc_T]
  rw [reaction,reaction,u,total_T,v]
  refine only_ends _ _ _ (fun x z => ?_)
  have a : loc x (pairOp K)ᵀ * JW e V = JW e V * loc x (pairOp K)ᵀ := remote_JW z false V
  rw [br,mul_sub,sub_mul,← Matrix.mul_assoc,a,Matrix.mul_assoc,remote_ends z,
    ← Matrix.mul_assoc (loc x (pairOp K)ᵀ),remote_ends z,Matrix.mul_assoc,a]
  simp only [Matrix.mul_assoc]

theorem edge_bound (e : Edge X) (K : ℕ) :
    Bnd (reaction (JW e (hop K)) (whole X (pairOp K))) 256 := by
  rw [edge_reaction]
  have h : Bnd (ends e (pairOp K)) (1+1) :=
    ((pair_bound K).loc' _).add ((pair_bound K).loc' _)
  exact (comm_bound h.T (comm_bound ((hop_bound K).JW' e) h)).mono (by norm_num)

end Kubo
end HH
