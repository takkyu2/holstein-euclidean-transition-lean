module

public import Holstein.LoopBlade

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

def part (a : Sites d L) (k : Fin d) (q : Tile d L M) : Chain d L M :=
  fun i => H a k (q i k)
def rest (a : Sites d L) (k : Fin d) (q : Tile d L M) := q - C (part a k q)

theorem Closed.rest (w : Closed q) (a : Sites d L) (k : Fin d) :
    Closed (Loop.rest a k q) := w.sub (C_closed _)

theorem part_zero (w : Closed q) (a : Sites d L) (k : Fin d) :
    part a k q k = 0 := by
  funext x; simp [part,w.zero,H]

theorem rest_same (w : Closed q) (a : Sites d L) (i k : Fin d) :
    rest a k q i k = P a k (q i k) := by
  have e : D i (part a k q k) = 0 := by funext x;simp [D,part_zero w]
  simp only [rest,Pi.sub_apply,C,e,sub_zero]
  rw [part,D_H,sub_sub_cancel]

theorem rest_other (w : Closed q) (a : Sites d L) (h : k ≠ i) (g : k ≠ j) :
    rest a k q i j = E a k (q i j) := by
  simp only [rest,Pi.sub_apply,C,part,D_H_comm g,D_H_comm h,← H_sub,← w.cycle,H_D,sub_sub_cancel]

theorem rest_keep (w : Closed q) (a : Sites d L) (k : Fin d) (h : q i j = 0) :
    rest a k q i j = 0 := by
  by_cases t : k = j
  · subst k;funext x;simp [rest_same w,h,P,sumLine]
  by_cases p : k = i
  · subst k;funext x;rw [(w.rest ..).rev j i,rest_same w,w.rev,h];simp [P,sumLine]
  rw [rest_other w _ p t,h];rfl

end Loop
end HH
