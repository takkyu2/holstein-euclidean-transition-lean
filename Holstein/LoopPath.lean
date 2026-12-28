module

public import Holstein.LoopReset

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}

theorem pos_line (a x : Sites d L) (i : Fin d) {n : ℕ} (h : n < L) :
    pos a i (atLine a i x n) = n := by
  simp [pos,atLine,cyclic_val,Nat.mod_eq_of_lt h]

theorem pos_other (a x : Sites d L) (e : i ≠ j) :
    pos a i (x+Period.shift j) = pos a i x := by
  simp [pos,Period.shift,delta,Pi.single_eq_of_ne e]

theorem pos_next (a x : Sites d L) (i : Fin d) :
    pos a i (x+Period.shift i) = (pos a i x+1)%L := by
  rw [← atLine_at a x i,← atLine_next]
  have h := pos_small a x i
  rw [atLine_at]
  by_cases t : pos a i x+1 < L
  · rw [pos_line _ _ _ t,Nat.mod_eq_of_lt t]
  rw [show pos a i x+1 = L by omega,atLine_end,pos_line _ _ _ (by omega),Nat.mod_self]

def D (i : Fin d) (f : Sites d L → M) (x : Sites d L) := f x - f (x+Period.shift i)
def H (a : Sites d L) (i : Fin d) (f : Sites d L → M) (x : Sites d L) :=
  -∑ n ∈ range (pos a i x), f (atLine a i x n)
def E (a : Sites d L) (i : Fin d) (f : Sites d L → M) (x : Sites d L) :=
  f (atLine a i x 0)
def sumLine (a : Sites d L) (i : Fin d) (f : Sites d L → M) (x : Sites d L) :=
  ∑ n ∈ range L, f (atLine a i x n)
def P (a : Sites d L) (i : Fin d) (f : Sites d L → M) (x : Sites d L) :=
  if pos a i x+1 = L then sumLine a i f x else 0

end Loop
end HH
