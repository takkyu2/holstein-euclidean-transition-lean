module

public import Holstein.LoopCage

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

structure Local (a : Sites d L) (r : ℕ) (q : Tile d L M) : Prop extends Closed q where
  lower : 1 ≤ r
  upper : r < L
  held : ∀ i j, confined a r (q i j)

theorem Local.zero_off (s : Local a r q) (u : k ≠ i) (v : k ≠ j) :
    rest a k q i j = 0 := (rest_other s.toClosed _ u v).trans ((s.held i j).E s.upper _)

theorem Local.retain (s : Local a r q) (k : Fin d) : Local a r (rest a k q) := by
  refine ⟨s.toClosed.rest ..,s.lower,s.upper,fun i j => ?_⟩
  by_cases h : k = j
  · subst k;rw [rest_same s.toClosed];exact (s.held i j).P s.lower _
  by_cases t : k = i
  · subst k;rw [(s.toClosed.rest ..).rev j i,rest_same s.toClosed]
    exact fun x w => by rw [Pi.neg_apply,(s.held j i).P s.lower _ x w,neg_zero]
  rw [s.zero_off t h];exact fun _ _ => rfl

def spanOut (a : Sites d L) : List (Fin d) → Tile d L M → Chain d L M
  | [], _ => 0
  | k :: l, q => part a k q + spanOut a l (rest a k q)

def leftOver (a : Sites d L) : List (Fin d) → Tile d L M → Tile d L M
  | [], q => q
  | k :: l, q => leftOver a l (rest a k q)

theorem balance (a : Sites d L) (l : List (Fin d)) (q : Tile d L M) :
    leftOver a l q = q-C (spanOut a l q) := by
  induction l generalizing q with
  | nil =>
    have j : C (0 : Chain d L M) = 0 := by funext i j x;simp [C,D]
    rw [leftOver,spanOut,j,sub_zero]
  | cons k l ih =>
    have h (u v : Chain d L M) : C (u+v) = C u+C v := by
      have p := C_sub (u+v) v
      rw [add_sub_cancel_right] at p
      exact (sub_eq_iff_eq_add.mp p.symm)
    rw [leftOver,ih,spanOut,h,rest];abel

end Loop
end HH
