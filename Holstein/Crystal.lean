module

public import Holstein.Wires

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

variable {d m L : ℕ} [NeZero m] [NeZero L]

theorem same_box (b : Bool) (x : Box d L) (i j : Fin m) : Link (b,x,i) (!b,x,j) := by
  refine ⟨by cases b <;> simp,(wire_pos _ _).mpr ⟨.inl (j-i),?_⟩⟩
  change (x + 0,i+(j-i)) = (x,j)
  rw [add_zero, add_comm i,sub_add_cancel]

theorem advance (b : Bool) (x : Box d L) (j : Fin m) (i : Fin d) :
    Relation.ReflTransGen Link (b,x,j) (b,x + delta i true,j) := by
  refine Relation.ReflTransGen.head (same_box b x j j) (.single ?_)
  refine ⟨by cases b <;> simp,(wire_pos _ _).mpr ⟨.inr (i,true),?_⟩⟩
  change (x + delta i true,j+0) = (x+delta i true,j)
  rw [add_zero]

theorem walk (b : Bool) (x : Box d L) (j : Fin m) (i : Fin d) (k : ℕ) :
    Relation.ReflTransGen Link (b,x,j) (b,x + k • delta i true,j) := by
  induction k with
  | zero => simpa using (Relation.ReflTransGen.refl (r:=Link) (a:=(b,x,j)))
  | succ n ih =>
    rw [succ_nsmul,← add_assoc]
    exact ih.trans (advance ..)

theorem steps (i : Fin d) (v : Fin L) :
    v.val • (delta i true : Box d L) = Pi.single i v := by
  funext k
  by_cases h : k = i
  · subst k
    simp only [Pi.smul_apply,delta,ite_true,Pi.single_eq_same]
    have a (n : ℕ) : (n • (1 : Fin L)).val = n % L := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul,Fin.val_add,ih,Fin.val_one',← Nat.add_mod]
    exact Fin.ext ((a v.val).trans (Nat.mod_eq_of_lt v.isLt))
  · simp [delta,Pi.single_eq_of_ne h]

theorem all_cells (b : Bool) (x y : Box d L) (j : Fin m) :
    Relation.ReflTransGen Link (b,x,j) (b,y,j) := by
  have gen (s : Finset (Fin d)) :
      Relation.ReflTransGen Link (b,x,j) (b,x + ∑ i ∈ s, Pi.single i ((y-x) i),j) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Relation.ReflTransGen.refl (r:=Link) (a:=(b,x,j)))
    | @insert i s hs ih =>
      rw [sum_insert hs,add_comm (Pi.single i ((y-x) i) : Box d L),← add_assoc,← steps]
      exact ih.trans (walk ..)
  have e : (∑ i, Pi.single i ((y-x) i)) = y-x := by
    funext a
    exact (Finset.sum_apply a univ (fun i => Pi.single i ((y-x) i))).trans
      ((sum_pi_single a (y-x) univ).trans (ite_eq_left (mem_univ _)))
  simpa only [e,add_comm x (y-x),sub_add_cancel] using gen univ

theorem connected (u v : Site (Index d m L)) : Relation.ReflTransGen Link u v := by
  obtain ⟨b,x,i⟩ := u
  obtain ⟨a,y,j⟩ := v
  refine (all_cells b x y i).trans ?_
  by_cases h : a = !b
  · subst a
    exact .single (same_box ..)
  · have e : a = !!b := by cases a <;> cases b <;> simp_all
    rw [e]
    exact (Relation.ReflTransGen.single (same_box b y i i)).tail (same_box (!b) y i j)

def shiftBy (a : Bool) (x : Index d m L) : Equiv.Perm (Site (Index d m L)) where
  toFun u := (a ^^ u.1,x+u.2)
  invFun u := (a ^^ u.1,-x+u.2)
  left_inv := by rintro ⟨b,i⟩; cases a <;> cases b <;> simp
  right_inv := by rintro ⟨b,i⟩; cases a <;> cases b <;> simp

theorem invariant (a : Bool) (x : Index d m L) (u v : Site (Index d m L)) :
    Link (shiftBy a x u) (shiftBy a x v) ↔ Link u v := by
  have e : (a ^^ u.1) ≠ (a ^^ v.1) ↔ u.1 ≠ v.1 := by
    cases a <;> cases u.1 <;> cases v.1 <;> decide
  simp only [Link,shiftBy,Equiv.coe_fn_mk,wire_pos,e,add_assoc,add_right_inj]

theorem transitive (u v : Site (Index d m L)) :
    ∃ f : Equiv.Perm (Site (Index d m L)), f u = v ∧
      ∀ i j, Link (f i) (f j) ↔ Link i j := by
  refine ⟨shiftBy (v.1 ^^ u.1) (v.2-u.2),?_,invariant _ _⟩
  rcases u with ⟨a,x⟩
  rcases v with ⟨b,y⟩
  cases a <;> cases b <;> simp [shiftBy]

theorem count_sites (d m L : ℕ) : Fintype.card (Site (Index d m L)) = 2*m*L^d := by
  simp only [Site,Index,Box,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool]
  ac_rfl

theorem crystal (d m : ℕ) [NeZero m] (h : 3 ≤ L) : Crystal d m L :=
  ⟨count_sites d m L,binary,symmetry,degree h,budget d m h,connected,transitive⟩

end Z8
end HH
