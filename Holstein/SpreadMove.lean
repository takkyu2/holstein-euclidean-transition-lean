module

public import Holstein.LoopUpper

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {n m s : ℕ} {A B : ℝ} {f g h : Sites d L → ℝ} {F G : Glow.Field d L}

structure Route (z : Sites d L) (r : ℕ) (u v : Sites d L → ℝ) (B : ℝ)
    (F : Glow.Field d L) : Prop where
  bound : ‖F‖ ≤ B
  outside : ∀ x i, r < sep x z → F (x,i) = 0
  law : ∀ x, Glow.div F x = u x-v x

def Move (z : Sites d L) (r : ℕ) (u v : Sites d L → ℝ) (B : ℝ) :=
  ∃ F, Route z r u v B F

theorem stationary (z : Sites d L) (r : ℕ) (u : Sites d L → ℝ) : Move z r u u 0 :=
  ⟨0,by simp,fun _ _ _ => rfl,by simp [Glow.div]⟩

theorem Move.expand (u : Move z r f g A) (w : ∀ x, sep x z ≤ r → sep x y ≤ R)
    (b : A ≤ B) : Move y R f g B := by
  obtain ⟨F,h⟩ := u
  exact ⟨F,h.bound.trans b,fun x i t => h.outside x i
    (lt_of_not_ge fun l => t.not_ge (w _ l)),h.law⟩

theorem Move.pad (u : Move z r f g A) (t : r ≤ R) (b : A ≤ B) : Move z R f g B :=
  u.expand (fun _ h => h.trans t) b

theorem Move.trans (u : Move z r f g A) (v : Move z r g h B) :
    Move z r f h (A+B) := by
  obtain ⟨F,t⟩ := u
  obtain ⟨G,w⟩ := v
  refine ⟨F+G,(norm_add_le ..).trans (add_le_add t.bound w.bound),fun x i b => ?_,fun x => ?_⟩
  · rw [PiLp.add_apply,t.outside x i b,w.outside x i b,add_zero]
  have e : Glow.div (F+G) x = Glow.div F x + Glow.div G x := by
    simp only [Glow.div,PiLp.add_apply,add_sub_add_comm,sum_add_distrib]
  rw [e,t.law,w.law];ring

theorem Move.back (u : Move z r f g A) : Move z r g f A := by
  obtain ⟨F,t⟩ := u
  refine ⟨-F,by rw [norm_neg];exact t.bound,fun x i b => ?_,fun x => ?_⟩
  · rw [PiLp.neg_apply,t.outside x i b,neg_zero]
  have e : Glow.div (-F) x = -Glow.div F x := by
    simp only [Glow.div,PiLp.neg_apply,neg_sub_neg,← sum_neg_distrib]
    apply sum_congr rfl;intro i _;ring
  rw [e,t.law,neg_sub]

end Spread
end HH
