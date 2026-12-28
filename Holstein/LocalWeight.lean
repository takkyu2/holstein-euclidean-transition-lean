module

public import Holstein.ExcitedIon

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {x y : Site X} {s r u v : Bool} {σ τ : Spins X}

omit [Fintype X] in
theorem defect_inj (σ : Spins X) (x : Site X) (u : Bool) :
    Function.Injective (defect (K:=K) σ x u) := by
  intro n m h
  exact congrArg Prod.snd (by simpa only [defect_site] using congrFun h x :
    ((true,u),n) = ((true,u),m))

theorem sum_incoming (τ : Spins X) (y : Site X) (r v : Bool) (F : Basis X K → ℝ) :
    (∑ z, F z * enter K y r v z (atomGround K τ)) =
    if τ y = r then ∑ n : Ph K, F (defect τ y v n) * shift r 0 n else 0 := by
  by_cases eq : τ y = r
  · rw [ite_eq_left eq]
    symm
    refine Fintype.sum_of_injective (defect τ y v) (defect_inj ..) _ _ ?_ ?_
    · intro z p
      have g : z ≠ defect τ y v (z y).2 := fun h => p ⟨_,h.symm⟩
      simp [atom_col,g]
    · intro n
      simp [atom_col,eq]
  · simp [atom_col,eq]

omit [Fintype X] in
theorem defect_eq (σ τ : Spins X) (x : Site X) (u v : Bool) (n : Ph K) :
    defect τ x v n = defect σ x u n ↔ v = u ∧ Function.update σ x (τ x) = τ := by
  rw [same_off_site]
  constructor
  · intro h
    have b := congrFun h x
    simp only [defect_site,Prod.mk.injEq,true_and] at b
    refine ⟨b.1,fun i g => ?_⟩
    have a := congrFun h i
    rw [defect_other τ g,defect_other σ g] at a
    exact congrArg (fun z : Ion K => z.1.2) a.symm
  · rintro ⟨rfl,h⟩
    funext i
    by_cases l : i=x
    · rw [l,defect_site,defect_site]
    rw [defect_other τ l,defect_other σ l,h i l]

theorem other_label (d : x ≠ y) (n : Ph K) :
    enter K x s u (defect τ y v n) (atomGround K σ) = 0 := by
  rw [atom_col,ite_eq_right]
  rintro ⟨_,h⟩
  have a := congrFun h x
  rw [defect_site,defect_other τ d] at a
  simp [vac] at a

theorem same_label (n : Ph K) (x : Site X) (s u v : Bool) (σ τ : Spins X) :
    enter K x s u (defect τ x v n) (atomGround K σ) =
    if σ x = s ∧ v = u ∧ Function.update σ x (τ x) = τ then shift s 0 n else 0 := by
  simp only [atom_col,defect_site,defect_eq]

end EndTrace
end HH
