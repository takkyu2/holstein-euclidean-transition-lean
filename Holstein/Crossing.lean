module

public import Holstein.Pile

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Twist

variable {B X Y : Type} [Fintype B] [Fintype X] [Fintype Y] [DecidableEq B]
    {K : ℕ} (E : B × X ↪ Y)

omit [Fintype B] [Fintype X] [Fintype Y] [DecidableEq B] in
theorem view_eq (s : Pile B X K) (b : B) (e : Edge X) :
    view (edge E b e) (fill E s) = view e (s b) :=
  Prod.ext (at_place E s (b,left e)) (at_place E s (b,right e))

theorem rows (s : Pile B X K) (b : B) (e : Edge X) :
    row (cross E) (bits s) (b,left e) * row (cross E) (bits s) (b,right e) =
      string (edge E b e) (fill E s) * string e (s b) := by
  let a := labels (fill E s)
  let v := labels (s b)
  let k := from_block s b
  rw [quotient,quotient]
  let f := edge E b e
  change prefixSign (left f) a * (prefixSign (left e) v * k) *
    (prefixSign (right f) a * (prefixSign (right e) v * k)) = _
  rw [show prefixSign (left f) a * (prefixSign (left e) v * k) *
      (prefixSign (right f) a * (prefixSign (right e) v * k)) =
      prefixSign (left f) a * prefixSign (right f) a *
        (prefixSign (left e) v * prefixSign (right e) v) * (k*k) by ring,
    prefixes,prefixes,from_sq,mul_one]
  have q : a (left f) = v (left e) := congrArg Prod.fst (at_place E s (b,left e))
  rw [q,mul_mul_mul_comm,sign_mul,one_mul,middle_string,middle_string]

theorem flipped {x y : Ion K} (h : par x = -par y) : x.1.1 ≠ y.1.1 := by
  intro e
  rw [par,par,e] at h
  cases a : y.1.1 <;> norm_num [a,sign] at h

variable [DecidableEq X] [DecidableEq Y]

omit [Fintype B] [Fintype X] [Fintype Y] in
theorem put_eq (s : Pile B X K) (b : B) (e : Edge X) (v : Duo K) :
    put (edge E b e) (fill E s) v =
      fill E (Function.update s b (put e (s b) v)) := by
  funext z
  change Function.update (Function.update (fill E s) (place E (b,left e)) v.1)
    (place E (b,right e)) v.2 z = _
  by_cases q : z ∈ Set.range (place E)
  · obtain ⟨⟨c,x⟩,rfl⟩ := q
    rw [at_place]
    by_cases h : c = b
    · subst c
      by_cases a : x = right e
      · subst x; simp [put]
      by_cases u : x = left e
      · subst x; simp [put,left,right]
      have q : place E (b,x) ≠ place E (b,left e) :=
        (place E).injective.ne (by simp [u])
      have r : place E (b,x) ≠ place E (b,right e) :=
        (place E).injective.ne (by simp [a])
      rw [Function.update_of_ne r,Function.update_of_ne q,at_place,Function.update_self]
      simp [put,a,u]
    · have l : place E (c,x) ≠ place E (b,left e) :=
        (place E).injective.ne (by simp [h])
      have r : place E (c,x) ≠ place E (b,right e) :=
        (place E).injective.ne (by simp [h])
      simp only [Function.update_of_ne r,Function.update_of_ne l,at_place,Function.update_of_ne h]
  · have n (y : B × Site X) : z ≠ place E y := fun h => q ⟨y,h.symm⟩
    rw [Function.update_of_ne (n _),Function.update_of_ne (n _),outside _ _ _ q,outside _ _ _ q]

omit [DecidableEq Y] in
theorem swap_sign (s t : Pile B X K) (b : B) (e : Edge X)
    (a : Function.update s b (put e (s b) (view e (t b))) = t)
    (p : hop K (view e (s b)) (view e (t b)) ≠ 0) :
    phase E s * phase E t =
      string (edge E b e) (fill E s) * string e (s b) := by
  rw [← rows]
  obtain ⟨h,k,_⟩ := hop_info p
  refine gauge_hop (symm E) (diag E) (square E) _ _ _ _
    (by simp [left,right]) (aligned E b e) (flipped h) (flipped k) ?_
  rintro ⟨c,x⟩ q r
  have z := congrFun (congrFun a c) x
  by_cases f : c = b
  · subst c
    have q' : x ≠ left e := by simpa using q
    have r' : x ≠ right e := by simpa using r
    rw [Function.update_self,put,Function.update_of_ne r',Function.update_of_ne q'] at z
    simp [bits,z]
  · rw [Function.update_of_ne f] at z
    simp [bits,z]

end Twist
end HH
