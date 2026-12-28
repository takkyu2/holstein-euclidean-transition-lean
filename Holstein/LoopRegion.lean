module

public import Holstein.LoopCage

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}

def front (a : Sites d L) (r : ℕ) (x : Sites d L) := ∀ i : Fin d, pos a i x ≤ r
def lower (z : Sites d L) (r : ℕ) := fun i : Fin d => z i - r • 1
def upper (z : Sites d L) (r : ℕ) := fun i : Fin d => z i + (r+1) • 1

theorem plus_val (v : Fin L) (h : r < L) :
    (v+r • 1).val = if v.val+r < L then v.val+r else v.val+r-L := by
  rw [Fin.val_add,cyclic_val,Nat.mod_eq_of_lt h]
  split
  · next e => rw [Nat.mod_eq_of_lt e]
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem start_axis (w : 2*r < L) (x z : Sites d L) (i : Fin d) :
    pos (lower z r) i x ≤ 2*r ↔ wrap (x i-z i) ≤ r := by
  unfold pos lower
  rw [show x i-(z i-r • 1) = x i-z i+r • 1 by abel,plus_val _ (by omega)]
  unfold wrap;split <;> omega

theorem end_axis (w : 2*r+1 < L) (x z : Sites d L) (i : Fin d) :
    L ≤ pos (upper z r) i x + (2*r+1) ↔ wrap (x i-z i) ≤ r := by
  unfold pos upper
  rw [← sub_sub]
  have t := plus_val (x i-z i-(r+1) • 1) (by omega : r+1 < L)
  rw [sub_add_cancel] at t
  unfold wrap
  split at t <;> omega

theorem start_ball (w : 2*r < L) : front (lower z r) (2*r) x ↔ sep x z ≤ r :=
  ⟨fun h => Finset.sup_le fun i _ => (start_axis w x z i).mp (h i),
   fun h i => (start_axis w x z i).mpr ((le_sup (f:=fun j => wrap (x j-z j)) (mem_univ i)).trans h)⟩

theorem end_ball (w : 2*r+1 < L) : cage (upper z r) (2*r+1) x ↔ sep x z ≤ r :=
  ⟨fun h => Finset.sup_le fun i _ => (end_axis w x z i).mp (h i),
   fun h i => (end_axis w x z i).mpr ((le_sup (f:=fun j => wrap (x j-z j)) (mem_univ i)).trans h)⟩

end Loop
end HH
