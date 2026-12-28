module

public import Holstein.LoopCost

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {f : Sites d L → ℤ} {q : Tile d L ℤ} {B : ℝ}

structure Bill (a : Sites d L) (r : ℕ) (q : Tile d L ℤ) (B : ℝ) : Prop where
  lo : 1 ≤ r
  pos : 0 ≤ B
  ready : Closed q
  held : ∀ i j, confined a r (q i j)
  fee : ∀ i j, costs (q i j) B

theorem Bill.shrink (t : Bill a r q B) (k : Fin d) : Bill a r (rest a k q) (r*B) := by
  have b := t.pos
  refine ⟨t.lo,by positivity,t.ready.rest ..,?_,?_⟩
  · by_cases g : r < L
    · exact (Local.retain ⟨t.ready,t.lo,g,t.held⟩ k).held
    exact fun _ _ _ e => (e (fun _ => by omega)).elim
  intro i j
  by_cases u : k=j
  · subst k;rw [rest_same t.ready];exact (t.fee i j).P (t.held i j) _
  by_cases v : k=i
  · subst k;rw [(t.ready.rest ..).rev j i,rest_same t.ready]
    intro x;rw [Pi.neg_apply,Int.cast_neg,abs_neg]
    exact (t.fee j i).P (t.held j i) _ _
  rw [rest_other t.ready _ v u]
  exact fun _ => (t.fee i j _).trans (le_mul_of_one_le_left b (by exact_mod_cast t.lo))

theorem Bill.size (t : Bill a r q B) (l : List (Fin d)) (i : Fin d) :
    costs (spanOut a l q i) ((r+1:ℝ)^l.length*(r*B)) := by
  induction l generalizing q B with
  | nil =>
    intro x;have j := t.pos;simp [spanOut];positivity
  | cons k l ih =>
    intro x
    rw [spanOut,Pi.add_apply,Pi.add_apply,Int.cast_add,List.length_cons,pow_succ]
    have j := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) t.pos)
      (one_le_pow₀ (by simp : (1:ℝ) ≤ r+1) (n:=l.length))
    exact (abs_add_le _ _).trans ((add_le_add ((t.fee i k).H (t.held i k) k x)
      (ih (t.shrink k) x)).trans (by linarith only [j]))

end Loop
end HH
