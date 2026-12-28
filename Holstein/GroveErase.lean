module

public import Holstein.GroveDelete

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Grove

open scoped ENNReal
open Period Z8 Wave Glow Globe
variable {d L r R N : ℕ} {x y z : Sites d L} {i j : Fin d}
    {A B C D : Finset (Roads d L)} {S T : Finset (Finset (Roads d L))}
    {U V : Glow.Field d L → ℝ} {F G H : Glow.Field d L}
    {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
    {l o : List (Sites d L)} {k m δ s t : ℝ}
variable [NeZero L] {M M' : Finset (Sites d L)}
variable {u v w : ℝ} {C₀ : Finset (Roads d L)}
variable {a c : Token d L} {p q : List (Token d L)} {O : Glow.Field d L → ℝ≥0∞}
variable {J : Glow.Field d L}

theorem Plan.erase (q : Plan k M p) (s : Seed (regions M p) u k V)
    (d₀ : 1 ≤ d) (d₁ : d ≤ 3) (h : 1024 ≤ k)
    (e : J ∈ spanOn (foot M)) (f : ∀ x ∉ M, ∀ i j, curl H x i j = 0)
    (a : ∀ y, flaw k V (y-J) - flaw k U y ≤ t)
    (b : F ∈ spanOn (foot M)) (v : Glow.Field d L) :
    stream k U 1 v p H J ≤ ENNReal.ofReal (exp
      (t+taxes u p v/2+Wave.base k F-gain k (v+(H-J))))*stream k V 1 0 p 0 F := by
  obtain ⟨S,Q,W,r⟩ := q.evaluate s d₀ d₁ h
  have w := r.outside_exp ((joint S).sub_mem (r.safe.accept f) (r.safe.off e)) v
  have j := stream_shift a p v H J
  rw [sub_self] at j
  simp only [Pi.zero_apply,zero_add] at w
  refine j.trans ((mul_le_mul_of_nonneg_left
    (w.trans (mul_le_mul_of_nonneg_left (r.floor b) bot_le)) bot_le).trans_eq ?_)
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 3
  ring

end Grove
end HH
