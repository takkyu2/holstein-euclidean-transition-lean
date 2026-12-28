module

public import Holstein.LoopNeutral
public import Holstein.LoopSweep

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

theorem sweep_two {a : Sites 2 L} {q : Tile 2 L M} (w : Closed q) (h : net (q 0 1) = 0) :
    C (spanOut a [0,1] q) = q := by
  let p := leftOver a [0,1] q
  have u : Closed p := (w.rest a 0).rest a 1
  have n : net (p 0 1) = 0 := by
    simp only [p,balance,Pi.sub_apply,net_sub,net_C,h,sub_self]
  have i : p 0 1 = 0 := by
    refine only_one (a:=a) n (fun x e j => ?_)
    change rest a 1 (rest a 0 q) 0 1 x ≠ 0 at e
    rw [rest_same (w.rest ..),(w.rest ..).rev 1 0,rest_same w] at e
    fin_cases j
    · by_contra t
      change ¬pos a 0 x+1=L at t
      apply e
      unfold P
      split
      · refine sum_eq_zero fun m _ => ?_
        simp only [Pi.neg_apply,pos_else _ _ _ (by decide : (1:Fin 2) ≠ 0),ite_eq_right t,neg_zero]
      rfl
    exact P_gate 1 e
  have e : p = 0 := by
    funext j k
    fin_cases j <;> fin_cases k
    · exact u.zero _
    · exact i
    · exact (u.rev 0 1).trans (by rw [i,neg_zero];rfl)
    exact u.zero _
  unfold p at e
  rw [balance] at e
  exact (sub_eq_zero.mp e).symm

def order (d : ℕ) := if h : d = 2 then
    [⟨0,by omega⟩,⟨1,by omega⟩] else (univ : Finset (Fin d)).toList

theorem order_length (d : ℕ) : (order d).length = d := by
  unfold order;split
  · next e => simp [e]
  simp

end Loop
end HH
