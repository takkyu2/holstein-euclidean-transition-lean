module

public import Holstein.TrunkNear
public import Holstein.TrunkDues
public import Holstein.GroveErase

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}
variable {a c : Token d L} {l : List (Token d L)}
variable {H J v : Glow.Field d L} {s t : ℝ}

def rate (b : ℕ) : ℝ := 1000000000*((b:ℝ)+1)

theorem rate_min (b : ℕ) : 1000000000 ≤ rate b := by
  unfold rate
  linarith [(Nat.cast_nonneg (α:=ℝ) b)]

theorem rate_pos (b : ℕ) : 0 < rate b := lt_of_lt_of_le (by norm_num) (rate_min b)

theorem debit (j : d ≤ 3) (h : 3 ≤ L) (i : near x (rank b (load q) A) A)
    (p : Tight b (load q) (neutral q) A) (t : Loop.encodes H (Loop.trim q A)) :
    fare x A + 32768*rank b (load q) A ≤ rate b*(A.card+‖H‖^2) := by
  have c := p.trim.near_ticket h t (marks_trim q A) i
  rw [labor,trim_mass] at c
  push_cast at c
  have e := Loop.flux_lower j t
  have r := Nat.cast_nonneg (α:=ℝ) (ticket x (insert x A))
  have g := Nat.cast_nonneg (α:=ℝ) A.card
  have y := mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) g
  have w := mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (sq_nonneg ‖H‖)
  unfold rate fare
  linarith only [c,e,r,g,y,w,sq_nonneg ‖H‖]

theorem offset (v H J : Glow.Field d L) (e : Wave.cut (Glow.flat univ) H = H) :
    ‖H‖^2 ≤ 3*(‖Wave.cut (Glow.flat univ) (v+(H-J))‖^2+‖J‖^2+‖v‖^2) := by
  let I := Glow.flat (univ : Finset (Roads d L))
  let W := Wave.cut I (v+(H-J))
  have j : H = W + Wave.cut I (J-v) := by
    unfold W
    rw [← Wave.cut_add,show v+(H-J)+(J-v)=H by abel]
    exact e.symm
  have u : ‖H‖ ≤ ‖W‖ + (‖J‖ + ‖v‖) :=
    (congrArg norm j).le.trans ((norm_add_le ..).trans
      (add_le_add_right ((Wave.shrink_cut ..).trans (norm_sub_le ..)) _))
  have a := pow_le_pow_left₀ (norm_nonneg _) u 2
  change ‖H‖^2 ≤ 3*(‖W‖^2+‖J‖^2+‖v‖^2)
  linarith only [a,sq_nonneg (‖W‖-‖J‖),sq_nonneg (‖W‖-‖v‖),sq_nonneg (‖J‖-‖v‖)]

end Trunk
end HH
