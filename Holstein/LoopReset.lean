module

public import Holstein.GlowResponse
public import Holstein.ArcWrap

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}

def pos (a : Sites d L) (i : Fin d) (x : Sites d L) := (x i-a i).val
def atLine (a : Sites d L) (i : Fin d) (x : Sites d L) (n : ℕ) :=
  Function.update x i (a i + n • 1)

theorem cyclic_val (n : ℕ) : (n • (1 : Fin L)).val = n % L := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,Fin.val_add,ih,Fin.val_one',← Nat.add_mod]

theorem cyclic (v : Fin L) : v.val • (1 : Fin L) = v :=
  Fin.ext ((cyclic_val _).trans (Nat.mod_eq_of_lt v.isLt))

omit [NeZero L] in
theorem pos_small (a x : Sites d L) (i : Fin d) : pos a i x < L := Fin.isLt _

theorem atLine_at (a x : Sites d L) (i : Fin d) : atLine a i x (pos a i x) = x := by
  simp [atLine,pos,cyclic]

theorem atLine_next (a x : Sites d L) (i : Fin d) (n : ℕ) :
    atLine a i x (n+1) = atLine a i x n + Period.shift i := by
  funext j
  by_cases e : j = i
  · subst j;simp [atLine,Period.shift,delta,add_assoc,succ_nsmul]
  simp [atLine,Period.shift,delta,e]

theorem atLine_end (a x : Sites d L) (i : Fin d) :
    atLine a i x L = atLine a i x 0 := by
  have t : L • (1:Fin L) = 0 := Fin.ext (by rw [cyclic_val,Nat.mod_self];rfl)
  simp [atLine,t]

theorem atLine_same (a x : Sites d L) (i : Fin d) (n : ℕ) :
    atLine a i (x+Period.shift i) n = atLine a i x n := by
  funext j
  by_cases e : j = i
  · subst j;simp [atLine]
  simp [atLine,Period.shift,delta,e]

theorem atLine_other (a x : Sites d L) (n : ℕ) (e : i ≠ j) :
    atLine a i (x+Period.shift j) n = atLine a i x n + Period.shift j := by
  funext k
  by_cases h : k=i
  · subst k;simp [atLine,Period.shift,delta,Pi.single_eq_of_ne e]
  simp [atLine,h]

end Loop
end HH
