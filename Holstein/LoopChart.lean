module

public import Holstein.LoopPatch

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

theorem front_flat (u : Chain d L M) (p : ∀ i j y, front a r y → C u i j y = 0)
    (b : r+1 < L) :
    ∃ f, ∀ i x, front a r x → Gd f i x = u i x := by
  have t (s : Finset (Fin d)) : ∃ f, ∀ i ∈ s, ∀ x, front a r x → D i f x = u i x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,h⟩ := ih
      let v := u-Gd f
      have e : C v = C u := by unfold v;rw [C_sub,C_grad,sub_zero]
      let g := H a i (v i)
      refine ⟨f+g,fun j y x w => ?_⟩
      have t := front_step v (by rw [e];exact p) b w i
      have c : D j (f+g) x = D j f x + D j g x := by simp only [D,Pi.add_apply];abel
      rw [c]
      obtain rfl|k := mem_insert.mp y
      · rw [show D _ g x = _ from t.1]
        simp [v,Gd]
      have r := t.2 j (fun l => hi (l.symm ▸ k)) (fun z l => by simp [v,Gd,h j k _ l])
      rw [show D j g x = 0 from r,h j k x w,add_zero]
  obtain ⟨f,h⟩ := t univ
  exact ⟨f,fun i => h i (mem_univ _)⟩

theorem patch (u : Chain d L M) (p : ∀ i j x, sep x z ≤ r → C u i j x = 0)
    (b : 2*r+1 < L) :
    ∃ f, ∀ i x, sep x z ≤ r → Gd f i x = u i x := by
  have t {x : Sites d L} := start_ball (x:=x) (z:=z) (by omega : 2*r < L)
  exact front_flat u (fun i j x h => p i j x (t.mp h)) b |>.imp fun _ s i x h => s i x (t.mpr h)

end Loop
end HH
