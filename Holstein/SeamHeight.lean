module

public import Holstein.StarChoice

@[expose] public section
noncomputable section

open Finset
namespace HH
namespace Seam

open Z8 Gas

variable {d L : ℕ} [NeZero L]

/-- An oblique height with odd increments. Its cut will have very small
connected components, including on a torus of odd period. -/
def rise (i : Fin d) : ℕ := if i.val = 0 then 1 else if i.val = 1 then 3 else 7

theorem rises (i : Fin d) : rise i = 1 ∨ rise i = 3 ∨ rise i = 7 := by
  unfold rise
  split_ifs <;> simp

def raw (x : Z8.Box d L) : Fin L := ∑ i, rise i • x i

def height (s : Fin 6) (x : Z8.Box d L) : Fin L :=
  raw x + Fin.ofNat L (80*s.val)

def level (s : Fin 6) (x : Z8.Box d L) : ℕ := (height s x).val

theorem bound (s : Fin 6) (x : Z8.Box d L) : level s x < L := (height s x).isLt

theorem advance (s : Fin 6) (x : Z8.Box d L) (i : Fin d) :
    height s (x+delta i true) = height s x + rise i • (1:Fin L) := by
  simp only [height,raw,Pi.add_apply,smul_add,sum_add_distrib]
  have h : (∑ j, rise j • (delta i true : Z8.Box d L) j) = rise i • (1:Fin L) := by
    rw [sum_eq_single i]
    · simp [delta]
    · intro j _ t
      simp [delta,Pi.single_eq_of_ne t]
    simp
  rw [h,add_right_comm]

omit [NeZero L] in
theorem wrap {a b : ℕ} (h : a < L) (k : b < L) :
    (a+b)%L = if a+b < L then a+b else a+b-L := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem one_val (e : 600 ≤ L) (n : ℕ) (h : n < L) :
    (n • (1:Fin L)).val = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u : (1:Fin L).val = 1 := by
      rw [Fin.coe_ofNat_eq_mod,Nat.mod_eq_of_lt (by omega)]
    rw [succ_nsmul,Fin.val_add,ih (by omega),u,Nat.mod_eq_of_lt (by omega)]

theorem axis (e : 600 ≤ L) (s : Fin 6) (x : Z8.Box d L) (i : Fin d) :
    level s (x+delta i true) =
      if level s x + rise i < L then level s x + rise i else level s x + rise i - L := by
  have h : rise i < L := by have := rises i; omega
  unfold level
  rw [advance,Fin.val_add,one_val e _ h,wrap (height s x).isLt h]

theorem translate (e : 600 ≤ L) (s : Fin 6) (x : Z8.Box d L) :
    level s x = if (raw x).val + 80*s.val < L then (raw x).val + 80*s.val
      else (raw x).val + 80*s.val - L := by
  have h : 80*s.val < L := by omega
  rw [level,height,Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt h,wrap (raw x).isLt h]

end Seam
end HH
