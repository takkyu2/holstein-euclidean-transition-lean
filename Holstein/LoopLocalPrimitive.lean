module

public import Holstein.LoopUpper

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

theorem local_exact (h : 2 ≤ d) (b : 2*r+1 < L) (w : C u = 0)
    (s : ∀ i x, r < sep x z → u i x = 0) :
    ∃ f, Gd f = u ∧ ∀ x, r < sep x z → f x = 0 := by
  let a := Loop.upper z r
  have t (i) : confined a (2*r+1) (u i) := fun _ e => s _ _ (lt_of_not_ge fun l =>
    e ((end_ball b).mpr l))
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  have p : D j (P a i (u i)) = 0 := by
    have e := sum_D_comm ne a (u i)
    rw [closed_sym w,sum_D] at e
    funext x
    simp only [D,P,pos_other _ _ ne]
    have y := sub_eq_zero.mp (congrFun e x : D j (sumLine a i (u i)) x = 0)
    rw [y,sub_self];rfl
  have e : spine a i u = 0 := by
    funext k
    unfold spine
    split
    · next l =>
      subst k;rw [rigid_line p a]
      exact ((t i).P (by omega) i).E b j
    exact (t k).E b i
  have g := erase a i u
  rw [w,e,zero_add,show part a i (0 : Tile d L M) = 0 by funext k x;simp [part,H],sub_zero] at g
  exact ⟨_,g.symm,fun x l => (t i).H _ _ (fun y => l.not_ge ((end_ball b).mp y))⟩

end Loop
end HH
