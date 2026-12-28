module

public import Holstein.Packing

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

variable {d m l L q : ℕ} [NeZero m] [NeZero l] [NeZero L]

theorem face_size (m : ℕ) [NeZero m] (i : Fin d) (v : Fin l) (C : ℝ) :
    (∑ x : Index d m l, if x.1 i = v then C else 0) = size (Index d m l)*C / l := by
  let f := fun (u : Fin l) (x : Index d m l) => if x.1 i = u then C else (0:ℝ)
  have e (u : Fin l) : (∑ x, f u x) = ∑ x, f v x := by
    refine Fintype.sum_equiv (Equiv.addRight ((Pi.single i (v-u),0) : Index d m l)) _ _
      fun x => ?_
    have q : x.1 i + (v-u) = v ↔ x.1 i = u := by
      have p : u + (v-u) = v := by rw [add_comm, sub_add_cancel]
      exact ⟨fun e => add_right_cancel (e.trans p.symm),fun e => e.symm ▸ p⟩
    simp only [Equiv.coe_addRight,Prod.fst_add,Pi.add_apply,Pi.single_eq_same,f,q]
  have p : 0 < (l:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  apply (eq_div_iff p.ne').mpr
  have h : (∑ u : Fin l, ∑ x, f u x) = size (Index d m l)*C := by
    rw [Finset.sum_comm]
    simp only [f,Fintype.sum_ite_eq,sum_const_univ]
  rw [show (∑ u : Fin l, ∑ x, f u x) = ∑ _ : Fin l, ∑ x, f v x from
    sum_congr rfl fun u _ => e u,sum_const_univ,show size (Fin l) = l by simp [size]] at h
  exact (mul_comm _ _).trans h

theorem injection_remainder {A T : Type} [Fintype A] [Fintype T] (E : A ↪ T)
    (f : T → ℝ) (C : ℝ) (h : ∀ i, |f i| ≤ C) :
    |(∑ i, f i) - ∑ j, f (E j)| ≤ (size T-size A)*C := by
  classical
  have g (u : T → ℝ) (p : ∀ i, 0 ≤ u i) : ∑ j, u (E j) ≤ ∑ i, u i := by
    rw [← sum_image E.injective.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => p i)
  have a := g (fun i => C - f i) fun i => sub_nonneg.mpr (abs_le.mp (h i)).2
  have b := g (fun i => C + f i) fun i => by linarith [(abs_le.mp (h i)).1]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const_univ] at a b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem same_edges (h : 3 ≤ l) (H : 3 ≤ L) (a : q*l ≤ L)
    (b : Box d q) (f : Edge (Index d m L) → ℝ) (hf : ∀ i, |f i| ≤ 16) :
    let E := packing d m a
    |(∑ x : Index d m l, ∑ j : Slot d m, f (E (b,x),E (b,x) + offset j)) -
      ∑ x : Index d m l, ∑ j : Slot d m, f (E (b,x),E (b,x + offset j))| ≤
        2*d*(size (Index d m l)*32/l) := by
  let E := packing d m a
  let g (j : Slot d m) (x : Index d m l) :=
    f (E (b,x),E (b,x) + offset j) - f (E (b,x),E (b,x + offset j))
  suffices r : |∑ j, ∑ x, g j x| ≤ 2*d*(size (Index d m l)*32/l) by
    rw [Finset.sum_comm] at r
    simpa only [g,sum_sub_distrib] using r
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [Fintype.sum_sum_type]
  have u (j : Fin m) : ∑ x, g (.inl j) x = 0 :=
    sum_eq_zero fun x _ => by simp only [g,E,packed_in,sub_self]
  simp only [u,abs_zero,sum_const_zero,zero_add]
  have n : size (Fin d × Bool) = 2*d := by simp [size,mul_comm]
  rw [← n,← sum_const_univ]
  refine sum_le_sum fun ⟨i,p⟩ _ => ?_
  rw [← face_size m i (rim l p) 32]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
  by_cases hx : x.1 i = rim l p
  · rw [ite_eq_left hx]
    exact (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans (by norm_num))
  · simp only [g,E,packed_out h H a b x i p hx,sub_self,abs_zero,ite_eq_right hx,le_refl]

end Z8
end HH
