module

public import Holstein.LoopSweep
public import Holstein.LoopPin

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

def spine (a : Sites d L) (k : Fin d) (u : Chain d L M) : Chain d L M :=
  fun i => if k = i then P a k (u i) else E a k (u i)

theorem erase (a : Sites d L) (k : Fin d) (u : Chain d L M) :
    u - part a k (C u) = spine a k u + Gd (H a k (u k)) := by
  funext i
  rw [Pi.sub_apply,Pi.add_apply,Gd,spine]
  by_cases e : k = i
  · subst k;rw [ite_eq_left rfl,part_zero (C_closed u),D_H];abel
  rw [ite_eq_right e,part,C,H_sub,H_D,D_H_comm e];abel

theorem collapse (a : Sites d L) (k : Fin d) (u : Chain d L M) :
    rest a k (C u) = C (spine a k u) := by
  rw [rest,← C_sub,erase,C_add,C_grad,add_zero]

theorem off_spine (a : Sites d L) (k : Fin d) (u : Chain d L M) (h : i ≠ j)
    (p : k = i ∨ D i (u j) = 0) : D i (spine a k u j) = 0 := by
  by_cases t : k = i
  · subst k;funext x;simp [spine,h,D,E,atLine_same]
  have g := p.resolve_left t
  have w (x) : u j x = u j (x+Period.shift i) := sub_eq_zero.mp (congrFun g x)
  by_cases e : k = j
  · subst k
    funext x
    simp [D,spine,P,pos_other _ _ t,sumLine,atLine_other _ _ _ t,← w]
  funext x
  simp [D,spine,e,E,atLine_other _ _ _ t,← w]

end Loop
end HH
