module

public import Holstein.LoopPrimitive
public import Holstein.LoopBlade

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

def period (u : Chain d L M) (i : Fin d) := sumLine 0 i (u i) 0

theorem closed_sym (w : C u = 0) (i j : Fin d) : D j (u i) = D i (u j) :=
  sub_eq_zero.mp (congrFun (congrFun w i) j)

theorem fixed_period (w : C u = 0) (i : Fin d) (x : Sites d L) :
    sumLine 0 i (u i) x = period u i := by
  apply stand
  intro j
  by_cases e : i = j
  · subst j; funext y;simp [D,sumLine,atLine_same]
  rw [sum_D_comm e,closed_sym w,sum_D]

theorem primitive (w : C u = 0) (p : period u = 0) :
    ∃ f : Sites d L → M, Gd f = u := by
  have t (s : Finset (Fin d)) : ∃ f : Sites d L → M, ∀ i ∈ s, D i f = u i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,h⟩ := ih
      let v := u i - D i f
      have b : P 0 i v = 0 := by
        funext x
        have r : sumLine 0 i v x = 0 := by
          have a : sumLine 0 i v x = sumLine 0 i (u i) x - sumLine 0 i (D i f) x := by
            simp [v,sumLine,sum_sub_distrib]
          rw [a,fixed_period w,p,sum_D];simp
        simp [P,r]
      have A (j) : D j (f+H 0 i v) = D j f+D j (H 0 i v) := by
        funext x; simp only [D,Pi.add_apply];abel
      refine ⟨f+H 0 i v,fun j e => ?_⟩
      rw [A]
      obtain rfl|a := mem_insert.mp e
      · rw [D_H,b,sub_zero];unfold v;abel
      have q : i ≠ j := fun e => hi (e.symm ▸ a)
      rw [D_H_comm q,h j a,show D j v = 0 by
        unfold v;rw [D_sub,closed_sym w,D_comm j i,h j a,sub_self]]
      simp [show H (0:Sites d L) i (0:Sites d L → M) = 0 by funext x;simp [H]]
  obtain ⟨f,h⟩ := t univ
  exact ⟨f,funext fun i => h i (mem_univ i)⟩

end Loop
end HH
