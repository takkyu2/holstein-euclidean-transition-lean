module

public import Holstein.OneElectron

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {x y : Site X} {s r u v : Bool} {σ τ : Spins X}

def defect (σ : Spins X) (x : Site X) (u : Bool) (n : Ph K) : Basis X K :=
  Function.update (atomGround K σ) x ((true,u),n)

omit [Fintype X] in
@[simp] theorem defect_site (σ : Spins X) (x : Site X) (u : Bool) (n : Ph K) :
    defect σ x u n x = ((true,u),n) := by simp [defect]

omit [Fintype X] in
theorem defect_other (σ : Spins X) (h : y ≠ x) (u : Bool) (n : Ph K) :
    defect σ x u n y = vac (σ y) := by simp [defect,h,atomGround]

omit [DecidableEq X] in
theorem vacuum_even (σ : Spins X) (K : ℕ) : oddSector (atomGround K σ) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨i,h⟩ := contains_single _ h
  simp [atomGround,vac] at h

theorem defect_odd (σ : Spins X) (x : Site X) (u : Bool) (n : Ph K) :
    oddSector (defect σ x u n) = true := by
  let a := atomGround K σ
  let b := defect σ x u n
  let q (z : Basis X K) (i : Site X) : ℤ :=
    if (z i).1.1 then 0 else if (z i).1.2 then 1 else -1
  have p : net b - net a = -(if σ x then 1 else -1) := by
    change ∑ i, q b i - ∑ i, q a i = _
    rw [← sum_sub_distrib,sum_eq_single x]
    · cases r : σ x <;> simp [q,b,a,atomGround,vac,r]
    · intro i _ h
      cases r : σ i <;> simp [q,b,a,defect_other σ h,atomGround,vac,r]
    · simp
  have e := vacuum_even σ K
  change oddSector a = false at e
  change oddSector b = true
  have w : net a % 2 ≠ 1 := by
    intro l
    simp [oddSector,l] at e
  rw [oddSector,beq_iff_eq]
  split at p <;> omega

theorem defect_energy (σ : Spins X) (x : Site X) (u : Bool) (n : Ph K) :
    energy (defect σ x u n) = n.val + 1/2 := by
  rw [energy,sum_eq_single x]
  · simp [atom]
  · intro i _ h
    simp [defect_other σ h,atom,vac]
  · simp

theorem atom_col (σ : Spins X) (K : ℕ) (x : Site X) (s u : Bool) (z : Basis X K) :
    enter K x s u z (atomGround K σ) =
      if σ x = s ∧ z = defect σ x u (z x).2 then shift s 0 (z x).2 else 0 := by
  have a : prefixSign x (labels (atomGround K σ)) = 1 := by
    simp [prefixSign,labels,atomGround,vac,sign]
  have eq : Function.update z x (atomGround K σ x) = atomGround K σ ∧ (z x).1 = (true,u) ↔
      z = defect σ x u (z x).2 := by
    rw [same_off_site]
    constructor
    · rintro ⟨h,q⟩
      funext j
      by_cases p : j = x
      · subst j; rw [defect_site,← q]
      · rw [defect_other σ p,h j p]; rfl
    · intro h
      exact ⟨fun j p => (congrFun h j).trans (defect_other _ p _ _),
        congrArg Prod.fst ((congrFun h x).trans (defect_site ..))⟩
  rw [enter,stringOp,mul_diagonal,a,mul_one]
  simp only [← eq]
  simp only [loc,embed,of_apply,ionize,tensor,unitM,disp,atomGround,vac,Prod.mk.injEq,
    true_and,Fin.val_zero,ite_mul,one_mul,zero_mul]
  split_ifs <;> grind

end EndTrace
end HH
