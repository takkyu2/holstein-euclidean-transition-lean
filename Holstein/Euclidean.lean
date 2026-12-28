module

public import Holstein.Surface

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {d L : ℕ} [NeZero L] {S : Type}

variable (M : Model (Z8.Box d L) S) {δ K R η κ w : ℝ} {r : Equiv.Perm S}

def axes (d L : ℕ) [NeZero L] :=
  univ.image fun j : Fin d => (Z8.delta j true : Z8.Box d L)

def openBox (d L : ℕ) [NeZero L] :=
  univ.filter fun x : Z8.Box d L => ∀ i, x i ≠ 0

theorem axis_count (u : M.dirs = axes d L) : M.dirs.card ≤ d := by
  rw [u,axes]
  exact card_image_le.trans_eq (by simp)

theorem axis_advance (u : M.dirs = axes d L)
    (P : (Z8.Box d L) → Prop) (h : ∀ x t, t ∈ M.dirs → P x → P (x+t))
    {x : (Z8.Box d L)} (w : P x) (i : Fin d) (n : ℕ) : P (x+n • Z8.delta i true) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [succ_nsmul,← add_assoc]
    exact h _ _ (u ▸ mem_image_of_mem _ (mem_univ i)) ih

theorem axis_sum (x : (Z8.Box d L)) : ∑ i, Pi.single i (x i) = x := by
  funext a
  exact (Finset.sum_apply a univ (fun i => Pi.single i (x i))).trans
    ((sum_pi_single a x univ).trans (ite_eq_left (mem_univ _)))

theorem axis_span (u : M.dirs = axes d L) : M.Spans := by
  intro P q h v
  have z (s : Finset (Fin d)) : P (∑ i ∈ s, Pi.single i (v i)) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s a ih =>
      rw [sum_insert a,add_comm,← Z8.steps]
      exact M.axis_advance u _ h ih i _
  rw [← axis_sum v]
  exact z univ

theorem axis_exit (x : (Z8.Box d L)) (j : Fin d) : ∃ n : ℕ, x+n • Z8.delta j true ∉ openBox d L := by
  refine ⟨(-x j).val,?_⟩
  rw [Z8.steps]
  exact fun p => (mem_filter.mp p).2 j (by simp)

theorem two_dirs (m : 2 ≤ d) : ∃ i j : Fin d, i ≠ j :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩

theorem axis_thin (u : M.dirs = axes d L) (m : 2 ≤ d) : M.Thin (openBox d L) := by
  intro t h
  rw [u,axes] at h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  obtain ⟨l,v,a⟩ := two_dirs m
  have p : ∃ i, i ≠ j := if r : l = j then ⟨v,r ▸ a.symm⟩ else ⟨l,r⟩
  obtain ⟨i,b⟩ := p
  refine ⟨0,fun n g => (mem_filter.mp g).2 i ?_⟩
  simp [Z8.delta,Pi.single_eq_of_ne b]

theorem axis_lane (u : M.dirs = axes d L) (m : 2 ≤ d) :
    ∃ t r, M.Lane (openBox d L) t r := by
  obtain ⟨i,j,g⟩ := two_dirs m
  refine ⟨Z8.delta i true,Z8.delta j true,?_,?_,fun x => axis_exit x i,fun x => axis_exit x j,?_⟩
  · rw [u]; exact mem_image_of_mem _ (mem_univ i)
  · rw [u]; exact mem_image_of_mem _ (mem_univ j)
  · intro x n b k l e
    funext a
    by_cases p : a = i
    · subst a
      simpa only [Pi.add_apply,Pi.smul_apply,Z8.delta,Pi.single_eq_of_ne g,
        smul_zero,add_zero] using congrFun e i
    simp [Z8.delta,Pi.single_eq_of_ne p]

end Model

end Wall
end HH
