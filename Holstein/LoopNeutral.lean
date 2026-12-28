module

public import Holstein.LoopCage

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

def net (f : Sites d L → M) := ∑ x, f x
theorem net_D (i : Fin d) (f : Sites d L → M) : net (D i f) = 0 := by
  have e : (∑ x, f (x+Period.shift i)) = ∑ x, f x :=
    Fintype.sum_equiv (Equiv.addRight (Period.shift i)) _ _ fun _ => rfl
  simp only [net,D,sum_sub_distrib,e,sub_self]

omit [NeZero L] in
theorem net_sub (f g : Sites d L → M) : net (f-g) = net f-net g := by
  simp [net,sum_sub_distrib]

theorem net_C (u : Chain d L M) (i j) : net (C u i j) = 0 := by
  rw [C,net_sub,net_D,net_D,sub_self]

theorem P_gate (i : Fin d) (h : P a i f x ≠ 0) : pos a i x+1 = L := by
  by_contra w;exact h (ite_eq_right w)

theorem PP_gate (h : P a j (P a i f) x ≠ 0) : pos a i x+1 = L := by
  by_cases w : j = i
  · subst j;exact P_gate i h
  by_contra e
  unfold P at h
  apply h
  split
  · refine sum_eq_zero fun n _ => ite_eq_right ?_
    rwa [pos_else _ _ _ w]
  rfl

theorem seam_unique (e : ∀ i, pos a i x+1=L) (h : ∀ i, pos a i y+1=L) : x = y := by
  funext i
  have t : pos a i x = pos a i y := Nat.add_right_cancel ((e i).trans (h i).symm)
  exact sub_left_inj.mp (Fin.ext t : x i-a i=y i-a i)

theorem only_one (w : net f = 0) (t : ∀ x, f x ≠ 0 → ∀ i, pos a i x+1=L) : f = 0 := by
  funext x
  by_contra h
  change f x ≠ 0 at h
  unfold net at w
  rw [sum_eq_single x (fun y _ l => by
    by_contra u;exact l (seam_unique (t _ u) (t _ h))) (by simp)] at w
  exact h w

end Loop
end HH
