module

public import Holstein.ZModel

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

variable {d m L : ℕ} [NeZero m] [NeZero L]

theorem one_val (h : 3 ≤ L) : (1 : Fin L).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

theorem one_ne (h : 3 ≤ L) : (1 : Fin L) ≠ 0 := by
  intro eq
  have q := one_val h
  rw [eq,Fin.val_zero] at q
  contradiction

theorem one_ne_neg (h : 3 ≤ L) : (1 : Fin L) ≠ -1 := by
  intro eq
  have e := congrArg Fin.val eq
  rw [Fin.val_neg,ite_eq_right (one_ne h),one_val h] at e
  omega

theorem delta_ne (h : 3 ≤ L) (i : Fin d) (b : Bool) : (delta i b : Box d L) ≠ 0 := by
  intro eq
  have e := congrFun eq i
  cases b <;> simp [delta,one_ne h] at e

theorem delta_inj (h : 3 ≤ L) {i j : Fin d} {b b' : Bool}
    (e : (delta i b : Box d L) = delta j b') : i = j ∧ b = b' := by
  have q := congrFun e i
  by_cases a : i = j
  · subst j
    cases b <;> cases b' <;> simp_all only [delta, Pi.single_eq_same,
      Bool.false_eq_true, ite_true, ite_false, one_ne_neg h, (one_ne_neg h).symm, and_self]
  · cases b <;> simp [delta,Pi.single_eq_of_ne a,one_ne h] at q

theorem offset_inj (h : 3 ≤ L) :
    Function.Injective (offset : Slot d m → Index d m L) := by
  rintro (i|⟨i,b⟩) (j|⟨j,b'⟩) e
  · exact congrArg Sum.inl (congrArg Prod.snd e)
  · exact ((delta_ne h j b') (congrArg Prod.fst e.symm)).elim
  · exact ((delta_ne h i b) (congrArg Prod.fst e)).elim
  · obtain ⟨rfl,rfl⟩ := delta_inj h (i:=i) (b:=b) (j:=j) (b':=b')
      (congrArg (Prod.fst : Index d m L → _) e)
    rfl

def back : Slot d m → Slot d m
  | .inl j => .inl (-j)
  | .inr (i,b) => .inr (i,!b)

theorem off_back (a : Slot d m) : (offset (back a) : Index d m L) = -offset a := by
  rcases a with j|⟨i,b⟩
  · simp [offset,back]
  · cases b <;> simp [offset,back,delta,Pi.single_neg]

theorem wire_pos (x y : Index d m L) :
    0 < wire d m L (x,y) ↔ ∃ a : Slot d m, x + offset a = y := by
  simp only [wire,neigh,mem_image,mem_univ,true_and]
  split <;> simp_all

theorem binary (e : Edge (Index d m L)) : wire d m L e = 0 ∨ wire d m L e = 1 := by
  unfold wire
  split <;> simp

theorem wire_one (x y : Index d m L) :
    wire d m L (x,y) = 1 ↔ ∃ a : Slot d m, x + offset a = y := by
  simp only [wire,neigh,mem_image,mem_univ,true_and]
  split <;> simp_all

theorem reverse_pos (x y : Index d m L) (h : 0 < wire d m L (x,y)) :
    0 < wire d m L (y,x) := by
  obtain ⟨a,rfl⟩ := (wire_pos x y).mp h
  exact (wire_pos _ _).mpr ⟨back a, by rw [off_back, add_neg_cancel_right]⟩

theorem equal_of_pos {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : 0 < a ↔ 0 < b) : a = b := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp_all

theorem symmetry (x y : Index d m L) : wire d m L (x,y) = wire d m L (y,x) :=
  equal_of_pos (binary _) (binary _) ⟨reverse_pos x y,reverse_pos y x⟩

theorem graph_sum {A : Type} [AddCommMonoid A] (h : 3 ≤ L)
    (x : Index d m L) (f : Index d m L → A) :
    ∑ y ∈ neigh x, f y = ∑ a : Slot d m, f (x + offset a) := by
  have hinj : Function.Injective (fun a : Slot d m => x + offset a) :=
    fun _ _ e => offset_inj h (add_left_cancel e)
  exact sum_image hinj.injOn

theorem hits (x : Index d m L) :
    univ.filter (fun y => 0 < wire d m L (x,y)) = neigh x := by
  apply Finset.ext
  intro y
  rw [Finset.mem_filter,wire_pos]
  simp only [neigh,mem_image,mem_univ,true_and]

theorem degree (h : 3 ≤ L) (x : Index d m L) :
    #{y | 0 < wire d m L (x,y)} = m + 2*d := by
  rw [hits]
  have hinj : Function.Injective (fun a : Slot d m => x + offset a) :=
    fun _ _ e => offset_inj h (add_left_cancel e)
  rw [neigh,card_image_of_injective _ hinj,card_univ]
  simp [Slot,Nat.mul_comm]

theorem degree_sum (h : 3 ≤ L) (x : Index d m L) :
    ∑ y, wire d m L (x,y) = m + 2*(d:ℝ) := by
  have e := degree h x
  rw [hits] at e
  simp only [wire,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter,sum_const,e]
  simp

theorem budget (d m : ℕ) [NeZero m] (h : 3 ≤ L) :
    Budget (wire d m L) (m + 2*(d:ℝ)) := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have rows : Rows (wire d m L) (m + 2*(d:ℝ)) := by
    refine ⟨fun e => ?_,fun i => (degree_sum h i).le,fun j => ?_⟩
    · rcases binary e with p|p <;> simp [p]
    · simp_rw [fun i => symmetry i j]
      exact (degree_sum h j).le
  have e : (fun a => wire d m L a ^ 2) = wire d m L := by
    funext a
    rcases binary a with p|p <;> simp [p]
  rw [Budget,e]
  exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) d],rows,rows⟩

end Z8
end HH
