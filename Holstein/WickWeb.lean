module

public import Holstein.WickRoute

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

open scoped Classical

def pin (C : Finset (Sites d L)) := if a : C.Nonempty then a.choose else 0

def path (C : Finset (Sites d L)) (y : Sites d L) :=
  if a : ∃ T, Way C (pin C) y (C.card+1) T then a.choose else 0

def arc (C : Finset (Sites d L)) (e : Roads d L) :=
  path C (streets d L e).1 - path C (streets d L e).2

structure Good (v : d ≤ 3) (C : Finset (Sites d L)) : Prop where
  filled : C.Nonempty
  connected : (grid v L).linked C

variable (a : Good v C)
include a

theorem Good.way (k : y ∈ (grid v L).halo C) :
    Way C (pin C) y (C.card+1) (path C y) := by
  have b : pin C ∈ C := by rw [pin,dite_eq_left a.filled];exact a.filled.choose_spec
  have h := route v a.connected b y k
  rw [path,dite_eq_left h]
  exact h.choose_spec

theorem Good.drop (k : e ∈ incident C) (f : Sites d L → ℝ) :
    arc C e (grad f) = grad f e := by
  obtain ⟨i,j⟩ := both_near v k
  rw [arc,AddMonoidHom.sub_apply,(a.way i).exact_grad,(a.way j).exact_grad,
    sub_sub_sub_cancel_right]
  rfl

theorem Good.distance (k : e ∈ incident C) (u : 0 ≤ h) (b : close C F h) :
    |arc C e F| ≤ (2*(C.card+1:ℝ))*h := by
  obtain ⟨i,j⟩ := both_near v k
  rw [arc,AddMonoidHom.sub_apply]
  refine (abs_sub ..).trans ((add_le_add ((a.way i).bound u b) ((a.way j).bound u b)).trans_eq ?_)
  push_cast;ring

end Wick
end HH
