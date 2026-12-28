module

public import Holstein.Read

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Heat Set

variable {β : ℝ} (d m : ℕ) [NeZero m] (t : ℝ)

theorem left_iff (hb : 1 ≤ β) {x r : ℝ}
    (s : HasDerivWithinAt (bulk d m t β) r (Iio x) x) (A : ℝ) :
    r ≤ A ↔ ∀ b > A, ∀ y < x, ∀ᶠ n in atTop, rho d m t β y n < b := by
  constructor
  · intro g b hb' y hy
    have q := (convex d m hb t).slope_le_of_hasDerivWithinAt_Iio
      (Set.mem_univ _) (Set.mem_univ _) hy s
    exact upper_read d m t hb hy (q.trans_lt (g.trans_lt hb'))
  · intro g
    by_contra! e
    obtain ⟨b,p,q⟩ := exists_between e
    obtain ⟨y,hy,u⟩ := (eventually_mem_nhdsWithin.and
      (left_read d m t hb s q (lt_add_one r))).exists
    obtain ⟨_,⟨v,_⟩,w⟩ := (u.and (g b p y hy)).exists
    exact v.not_ge w.le

theorem right_iff (hb : 1 ≤ β) {x r : ℝ}
    (s : HasDerivWithinAt (bulk d m t β) r (Ioi x) x) (A : ℝ) :
    A ≤ r ↔ ∀ a < A, ∀ y > x, ∀ᶠ n in atTop, a < rho d m t β y n := by
  constructor
  · intro g a ha y hy
    have q := (convex d m hb t).le_slope_of_hasDerivWithinAt_Ioi
      (Set.mem_univ _) (Set.mem_univ _) hy s
    exact lower_read d m t hb hy (ha.trans_le (g.trans q))
  · intro g
    by_contra! e
    obtain ⟨b,p,q⟩ := exists_between e
    obtain ⟨y,hy,u⟩ := (eventually_mem_nhdsWithin.and
      (right_read d m t hb s (sub_one_lt r) p)).exists
    obtain ⟨_,⟨_,v⟩,w⟩ := (u.and (g b q y hy)).exists
    exact w.not_ge v.le

theorem side_at_positive (hb : 1 ≤ β) {x a b : ℝ} (hx : 0 < x)
    (l : HasDerivWithinAt (bulk d m t β) a (Iio x) x)
    (r : HasDerivWithinAt (bulk d m t β) b (Ioi x) x) :
    0 ≤ a ∧ b ≤ 1 := by
  constructor
  · by_contra! e
    obtain ⟨n,q⟩ := ((left_iff d m t hb l a).mp le_rfl 0 e 0 hx).exists
    exact q.ne (half d m (show 3 ≤ n+3 by omega) t hb)
  · by_contra! e
    obtain ⟨n,q⟩ := ((right_iff d m t hb r b).mp le_rfl 1 e (x+1) (lt_add_one x)).exists
    exact q.not_ge (abs_lt.mp (finite_density d m (show 3 ≤ n+3 by omega) t hb (x+1))).2.le

theorem strict_gap (hb : 1 ≤ β) {x a b : ℝ}
    (l : HasDerivWithinAt (bulk d m t β) a (Iio x) x)
    (r : HasDerivWithinAt (bulk d m t β) b (Ioi x) x) :
    a < b ↔ ∃ A B, A < B ∧
      (∀ y < x, ∀ᶠ n in atTop, rho d m t β y n < A) ∧
      (∀ y > x, ∀ᶠ n in atTop, B < rho d m t β y n) := by
  constructor
  · intro h
    obtain ⟨u,au,ub⟩ := exists_between h
    obtain ⟨v,uv,vb⟩ := exists_between ub
    exact ⟨u,v,uv,(left_iff d m t hb l a).mp le_rfl u au,
      (right_iff d m t hb r b).mp le_rfl v vb⟩
  · rintro ⟨A,B,h,g,p⟩
    have u : a ≤ A := (left_iff d m t hb l A).mpr fun c e y hy =>
      (g y hy).mono fun _ q => q.trans e
    have v : B ≤ b := (right_iff d m t hb r B).mpr fun c e y hy =>
      (p y hy).mono fun _ q => e.trans q
    exact (u.trans_lt h).trans_le v

theorem crossing_unique {x y a b : ℝ}
    (h : a < b) (w : ∀ z < x, ∀ᶠ n in atTop, rho d m t β z n < a)
    (q : ∀ z > y, ∀ᶠ n in atTop, b < rho d m t β z n) : x ≤ y := by
  by_contra! e
  obtain ⟨z,yz,zx⟩ := exists_between e
  obtain ⟨_,p,r⟩ := ((w z zx).and (q z yz)).exists
  exact h.not_ge (r.trans p).le

end Z8
end HH
