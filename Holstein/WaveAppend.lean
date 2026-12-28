module

public import Holstein.WaveContract

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j : List E}

omit [FiniteDimensional ℝ E] in
theorem translate_space (l j : List E) : space (l++j) = space l ⊔ space j := by
  induction l with
  | nil => simp [space]
  | cons d l h => simp only [List.cons_append,space,h,sup_assoc]

omit [FiniteDimensional ℝ E] in
theorem one_end (l j : List E) : space l ≤ space (l++j) := by
  rw [translate_space];exact le_sup_left

omit [FiniteDimensional ℝ E] in
theorem other_end (l j : List E) : space j ≤ space (l++j) := by
  rw [translate_space];exact le_sup_right

omit [FiniteDimensional ℝ E] in
theorem extend_basis (p : basis (l++j)) : basis j := by
  induction l with
  | nil => exact p
  | cons d l h => exact h p.2

omit [FiniteDimensional ℝ E] in
theorem reduce_append (l j : List E) (U : E → ℝ) :
    reduce (l++j) U = reduce l (reduce j U) := by
  induction l with
  | nil => rfl
  | cons d l h => simp only [List.cons_append,reduce,h]

theorem cut_space (l : List E) (I : Submodule ℝ E) (x : E) :
    x ∈ space (l.map (cut I)) ↔ ∃ v ∈ space l, cut I v = x := by
  induction l generalizing x with
  | nil => simp [space,cut,eq_comm]
  | cons d l h =>
    rw [List.map_cons,space_iff]
    constructor
    · rintro ⟨t,z,a,rfl⟩
      obtain ⟨v,m,rfl⟩ := (h _).mp a
      exact ⟨_,space_iff.mpr ⟨t,v,m,rfl⟩,by rw [cut_add,cut_smul]⟩
    rintro ⟨v,m,rfl⟩
    obtain ⟨t,z,a,rfl⟩ := space_iff.mp m
    exact ⟨t,_,(h _).mpr ⟨z,a,rfl⟩,by rw [cut_add,cut_smul]⟩

theorem cut_basis (p : basis (l++j)) : basis (l.map (cut (space j))) := by
  induction l with
  | nil => trivial
  | cons d l ih =>
    rw [List.cons_append,basis] at p
    rw [List.map_cons,basis]
    refine ⟨?_,ih p.2⟩
    intro e
    obtain ⟨y,h,a⟩ := (cut_space _ _ _).mp e
    refine p.1 ?_
    rw [translate_space,Submodule.mem_sup]
    refine ⟨y,h,d-y,?_,by abel⟩
    have m := (space j).sub_mem (cut_dif (space j) d) (cut_dif (space j) y)
    rwa [a,sub_sub_sub_cancel_right] at m

end Wave
end HH
