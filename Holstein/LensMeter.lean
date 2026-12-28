module

public import Holstein.LensCancel

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
variable [NeZero N] [NeZero S.m] {b : ℝ} {P : Wall.Dist (Tri.Sample d N L)}
open Z8
open scoped Classical
variable {i j : Sites d L} {w u : Picks S (Sites d L)}
variable {m : ℕ}

def listen (i j : Sites d L) (α β : Pick m) (l : Sites d L) : Pick m :=
  if l = i then α else if l = j then β else none

omit [NeZero L] [NeZero N] [NeZero S.m] in
theorem two_sites (i j : Sites d L) (α β : Pick S.m) :
    limited (S:=S) (listen i j α β) i j :=
  fun _ h k => by rw [listen,ite_eq_right h,ite_eq_right k]

def meter (S : Trial ρ₀) [NeZero S.m] (v : ℝ) (i j : Sites d L) (N : ℕ) (α β : Pick S.m) :=
  response S v (listen i j α β) i j N

omit [NeZero N] in
theorem reflect (e : i ≠ j) (α β : Pick S.m) :
    meter S v i j N α β = meter S v j i N β α := by
  have q : listen i j α β = listen j i β α := by
    funext l
    by_cases h : l = i
    · simp [listen,h,e]
    simp [listen,h]
  unfold meter response
  rw [q]
  refine sum_congr rfl fun z _ => ?_
  rw [align,align,← Real.cos_neg,neg_sub]

omit [NeZero N] [NeZero S.m] in
theorem symmetric (i j : Sites d L) : fade i j = fade j i := by
  have a (x : Fin L) : wrap (-x) = wrap x := by
    by_cases e : x = 0
    · simp [e]
    rw [wrap,wrap,Fin.val_neg,ite_eq_right e];omega
  have q : sep i j = sep j i := by
    apply Finset.sup_congr rfl
    intro l _
    rw [← a,neg_sub]
  rw [fade,fade,q]

theorem sample_low (p : Law false S v b P) (i j : Sites d L) (α β : Pick S.m) :
    |meter S v i j N α β| ≤ cap * fade i j :=
  low p (two_sites i j _ _)

theorem step (p : Law true S v b P) (e : i ≠ j) (α : Pick S.m)
    (f : Bool) (l r : Fin S.m) :
    |meter S v i j N α (some (f,l)) - meter S v i j N α (some (!f,r))| ≤
      2 * (cap * fade i j) := by
  refine high p (two_sites _ _ _ _) (two_sites _ _ _ _) (Equiv.swap l r)
    (by simp [listen]) ?_
  rw [listen,listen,ite_eq_right (Ne.symm e),ite_eq_left rfl,ite_eq_right (Ne.symm e),
    ite_eq_left rfl]
  change some (!f,r) = some (!f,Equiv.swap l r l)
  rw [Equiv.swap_apply_left]

theorem vary_right (p : Law true S v b P) (e : i ≠ j) (α : Pick S.m)
    (x y : Site (Fin S.m)) :
    |meter S v i j N α (some x) - meter S v i j N α (some y)| ≤ 4 * (cap * fade i j) := by
  rcases x with ⟨f,l⟩
  rcases y with ⟨g,r⟩
  have q := step p e α f l r
  by_cases h : g = !f
  · subst g
    exact q.trans (mul_le_mul_of_nonneg_right (by norm_num) (by
      unfold cap fade;positivity))
  have k := step p e α (!f) r r
  rw [show (!!f) = g by cases f <;> cases g <;> simp_all] at k
  exact (abs_sub_le _ (meter S v i j N α (some (!f,r))) _).trans (by linarith only [k,q])

theorem vary_left (p : Law true S v b P) (e : i ≠ j) (β : Pick S.m)
    (x y : Site (Fin S.m)) :
    |meter S v i j N (some x) β - meter S v i j N (some y) β| ≤ 4 * (cap * fade i j) := by
  rw [reflect e,reflect e,symmetric]
  exact vary_right p e.symm β x y

end Lens
end HH
