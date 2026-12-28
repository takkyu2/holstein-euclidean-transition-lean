module

public import Holstein.WickWay

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}

theorem forward (a : e ∈ incident C) (p : Way C x (streets d L e).1 n P) :
    Way C x (streets d L e).2 (n+1) (P - read e) := by
  constructor
  · intro F h b j
    refine (abs_sub (P F) (F e)).trans ((add_le_add (p.bound b j) (j e a)).trans_eq ?_)
    push_cast;ring
  · intro f
    change P (grad f) - grad f e = _
    rw [p.exact_grad,grad_eval,streets];ring
  intro u
  obtain ⟨m,t⟩ := p.integral u
  exact ⟨m-u e.2 e.1,by rw [sub_smul,← t,← turned e u];rfl⟩

theorem backward (a : e ∈ incident C) (p : Way C x (streets d L e).2 n P) :
    Way C x (streets d L e).1 (n+1) (P + read e) := by
  constructor
  · intro F h b j
    refine (abs_add_le (P F) (F e)).trans ((add_le_add (p.bound b j) (j e a)).trans_eq ?_)
    push_cast;ring
  · intro f
    change P (grad f) + grad f e = _
    rw [p.exact_grad,grad_eval,streets];ring
  intro u
  obtain ⟨m,t⟩ := p.integral u
  exact ⟨m+u e.2 e.1,by rw [add_smul,← t,← turned e u];rfl⟩

end Wick
end HH
