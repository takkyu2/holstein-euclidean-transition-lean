module

public import Holstein.Permute

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace


inductive Chunks : Text → Prop
  | nil : Chunks []
  | flat (b e : Bool) {p : Text} : Chunks p → Chunks ((b,e,e)::p)
  | pair (e : Bool) {p : Text} : Chunks p →
      Chunks ((false,!e,e)::(false,e,!e)::p)

theorem total_cons (a : Letter) (p : Text) : total (a::p) = grade a + total p := by
  simp [total]
theorem total_append (p q : Text) : total (p++q) = total p + total q := by simp [total]
theorem small_grade (a : Letter) : -1 ≤ grade a ∧ grade a ≤ 1 := by
  rcases a with ⟨b,i,j⟩
  cases i <;> cases j <;> norm_num [grade]

theorem find_opposite {p : Text} {k : ℤ} (t : total p = k) (g : k=1 ∨ k = -1) :
    ∃ a ∈ p, grade a = k := by
  by_contra! h
  rcases g with rfl|rfl
  · have e : total p ≤ 0 := by
      have v (i) (hi : i ∈ p) : grade i ≤ (fun _ : Letter => (0:ℤ)) i := by
        have := (small_grade i).2
        have := h i hi
        dsimp;omega
      simpa [total] using List.sum_le_sum v
    omega
  have e : 0 ≤ total p := List.sum_nonneg fun i hi => by
    obtain ⟨a,w,rfl⟩ := List.mem_map.mp hi
    have := (small_grade a).1
    have := h a w
    omega
  omega

theorem match_grades {a b : Letter} (u : a.2.1 ≠ a.2.2) (e : grade b = -grade a) :
    canon a = (false,!a.2.2,a.2.2) ∧ canon b = (false,a.2.2,!a.2.2) := by
  rcases a with ⟨s,i,j⟩
  rcases b with ⟨t,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> norm_num [grade,canon] at *

theorem permute_neutral (p : Text) (z : total p = 0) :
    ∃ q, (p.map canon).Perm q ∧ Chunks q := by
  cases p with
  | nil => exact ⟨[],List.Perm.nil,Chunks.nil⟩
  | cons a p =>
    rw [total_cons] at z
    by_cases u : a.2.1 = a.2.2
    · have g : grade a = 0 := by simp [grade,u]
      obtain ⟨q,w,b⟩ := permute_neutral p (by omega)
      have h : canon a = (a.1,a.2.2,a.2.2) := by
        rcases a with ⟨i,j,k⟩
        simp only at u
        subst j; simp [canon]
      rw [List.map_cons,h]
      exact ⟨_,w.cons _,Chunks.flat _ _ b⟩
    have t : -grade a=1 ∨ -grade a = -1 := by
      rcases a with ⟨b,i,j⟩
      cases i <;> cases j <;> norm_num [grade] at *
    obtain ⟨b,h,j⟩ := find_opposite (p:=p) (k:= -grade a) (by omega) t
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
    rw [total_append,total_cons] at z
    obtain ⟨q,k,d⟩ := permute_neutral (l++r) (by rw [total_append];omega)
    have w : (l ++ b::r).Perm (b::(l++r)) :=
      (List.perm_cons_append_cons b (List.Perm.refl (l++r))).symm
    obtain ⟨u₁,u₂⟩ := match_grades u j
    refine ⟨_,((w.cons a).map canon).trans ?_,Chunks.pair a.2.2 d⟩
    rw [List.map_cons,List.map_cons,u₁,u₂]
    exact (k.cons _).cons _
termination_by p.length
decreasing_by all_goals subst_vars; simp_all

end Moment
end HH
