module

public import Holstein.ThermalZ
public import Holstein.TileTrace

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

variable {d m l L q : ℕ} [NeZero m] [NeZero l] [NeZero L]

def coord (a : q*l ≤ L) (b : Fin q) (x : Fin l) : Fin L :=
  ⟨x.val+l*b.val, by
    have h := Nat.mul_le_mul_left l (show b.val+1 ≤ q from b.isLt)
    rw [Nat.mul_succ,Nat.mul_comm l q] at h
    omega⟩

omit [NeZero l] [NeZero L] in
theorem coord_inj (a : q*l ≤ L) {b c : Fin q} {x y : Fin l}
    (h : coord a b x = coord a c y) : b = c ∧ x = y := by
  have e : x.val + l*b.val = y.val + l*c.val := congrArg Fin.val h
  have m' := congrArg (· % l) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at m'
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < l)
    (Nat.add_left_cancel (m' ▸ e : y.val + l*b.val = y.val + l*c.val))), Fin.ext m'⟩

def packing (d m : ℕ) (a : q*l ≤ L) : Box d q × Index d m l ↪ Index d m L where
  toFun p := (fun i => coord a (p.1 i) (p.2.1 i), p.2.2)
  inj' := by
    rintro ⟨b,x,i⟩ ⟨c,y,j⟩ e
    change ((fun k => coord a (b k) (x k)),i) = ((fun k => coord a (c k) (y k)),j) at e
    have r (k) := coord_inj a (congrFun (Prod.mk.inj e).1 k)
    exact Prod.ext (funext fun k => (r k).1)
      (Prod.ext (funext fun k => (r k).2) (Prod.mk.inj e).2)

theorem valid_next (h : 3 ≤ l) {x : Fin l} (hx : x ≠ -1) : x.val + 1 < l := by
  by_contra! e
  apply hx
  apply Fin.ext
  rw [Fin.val_neg,ite_eq_right (one_ne h),one_val h]
  omega

theorem coord_next (h : 3 ≤ l) (H : 3 ≤ L) (a : q*l ≤ L) (b : Fin q) (x : Fin l)
    (hx : x ≠ -1) : coord a b (x+1) = coord a b x + 1 := by
  have r : (x+1).val = x.val+1 := by
    rw [Fin.val_add,one_val h,Nat.mod_eq_of_lt (valid_next h hx)]
  have e : (coord a b (x+1)).val = (coord a b x).val+1 := by
    simp only [coord,r]
    omega
  apply Fin.ext
  rw [e,Fin.val_add,one_val H,← e,Nat.mod_eq_of_lt (coord a b _).isLt]

def rim (l : ℕ) [NeZero l] (p : Bool) : Fin l := if p then -1 else 0

theorem coord_shift (h : 3 ≤ l) (H : 3 ≤ L) (a : q*l ≤ L) (b : Fin q) (x : Fin l)
    (p : Bool) (hx : x ≠ rim l p) :
    coord a b (x + (if p then 1 else -1)) = coord a b x + (if p then 1 else -1) := by
  cases p
  · change x ≠ 0 at hx
    have n : x + -1 ≠ -1 := fun r => hx (add_right_cancel (r.trans (zero_add _).symm))
    have r := coord_next h H a b _ n
    rw [neg_add_cancel_right] at r
    simp only [Bool.false_eq_true,ite_false]
    rw [r, add_neg_cancel_right]
  · exact coord_next h H a b x hx

theorem packed_in (a : q*l ≤ L) (b : Box d q) (x : Index d m l) (j : Fin m) :
    packing d m a (b,x + offset (.inl j)) = packing d m a (b,x) + offset (.inl j) := by
  rcases x with ⟨x,i⟩
  simp [offset,packing]

theorem packed_out (h : 3 ≤ l) (H : 3 ≤ L) (a : q*l ≤ L)
    (b : Box d q) (x : Index d m l) (i : Fin d) (p : Bool) (hx : x.1 i ≠ rim l p) :
    packing d m a (b,x + offset (.inr (i,p))) =
      packing d m a (b,x) + offset (.inr (i,p)) := by
  refine Prod.ext (funext fun k => ?_) rfl
  change coord a (b k) (x.1 k + delta i p k) = coord a (b k) (x.1 k) + delta i p k
  by_cases r : k = i
  · subst k
    simp only [delta,Pi.single_eq_same]
    exact coord_shift h H a _ _ _ hx
  · simp [delta,Pi.single_eq_of_ne r]

end Z8
end HH
