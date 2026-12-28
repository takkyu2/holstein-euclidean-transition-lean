module

public import Holstein.ColorNet

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

open Tri Wall.Model
variable {d L : ℕ} [NeZero L]

def wrap (a : Fin L) := min a.val (L-a.val)

def sep (i j : Box d L) := univ.sup (fun k => wrap (i k - j k))

theorem wrap_step (h : 3 ≤ L) (a : Fin L) :
    wrap (a+1) ≤ wrap a+1 ∧ wrap a ≤ wrap (a+1)+1 := by
  have e : (1:Fin L).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have v : (a+1).val = (a.val+1)%L := by rw [Fin.val_add,e]
  by_cases u : a.val+1 < L
  · rw [Nat.mod_eq_of_lt u] at v
    unfold wrap
    omega
  rw [show a.val+1 = L by omega,Nat.mod_self] at v
  unfold wrap
  omega

omit [NeZero L] in
theorem sep_bound (x y : Box d L) : sep x y ≤ L :=
  Finset.sup_le fun _ _ => (min_le_left ..).trans (Fin.isLt _).le

theorem sep_self (x : Box d L) : sep x x = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => ?_)
  simp [wrap]

theorem sep_step (h : 3 ≤ L) (x y : Box d L) (k : Fin d) :
    sep (x+delta k true) y ≤ sep x y + 1 ∧ sep x y ≤ sep (x+delta k true) y + 1 := by
  have l (x : Box d L) (i : Fin d) : wrap (x i - y i) ≤ sep x y :=
    Finset.le_sup (f:=fun j => wrap (x j - y j)) (mem_univ i)
  have q (i : Fin d) : wrap ((x+delta k true : Box d L) i - y i) ≤ wrap (x i-y i)+1 ∧
      wrap (x i-y i) ≤ wrap ((x+delta k true : Box d L) i - y i)+1 := by
    by_cases e : i=k
    · subst i
      simpa [delta,add_sub_right_comm] using wrap_step h (x k-y k)
    simp [delta,Pi.single_eq_of_ne e]
  exact ⟨Finset.sup_le fun i _ => (q i).1.trans (Nat.add_le_add_right (l x i) _),
    Finset.sup_le fun i _ => (q i).2.trans (Nat.add_le_add_right (l _ i) _)⟩

end Z8
end HH
