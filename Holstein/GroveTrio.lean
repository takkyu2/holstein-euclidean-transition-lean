module

public import Holstein.GroveThree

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

theorem Result.visible {Q : Glow.Field d L → ℝ} (r₀ : Result M p u k P U S Q V)
    (h : 1024 ≤ k) (e : reads x y F) (b : ‖F‖ ≤ 30)
    (g : ∀ a ∈ p, outer a.n ≤ sep x a.z ∧ outer a.n ≤ sep y a.z) :
    stream k U (Wave.defect F) 0 p 0 0 ≤ ENNReal.ofReal (3840/k) * stream k U 1 0 p 0 0 := by
  have t : 0 < k := by linarith
  rw [show 3840/k=8*(480/k) by ring]
  apply r₀.coherent _ (by positivity) ((div_le_iff₀ t).mpr (by linarith))
    fun a v => e.quiet (g a v).1 (g a v).2
  rw [show 2*(k-k/16)*(480/k)=900 by field_simp;ring]
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans (by norm_num)

theorem three (x y : Sites 3 L) (k : ℝ) (h : 1024 ≤ k)
    (p : List (Token 3 L)) (M : Finset (Sites 3 L)) (U : Glow.Field 3 L → ℝ)
    (r : Plan k M p) (a : Seed (regions M p) u k U)
    (g : ∀ a ∈ p, outer a.n ≤ sep x a.z ∧ outer a.n ≤ sep y a.z) :
    ∃ F, reads x y F ∧ stream k U (Wave.defect F) 0 p 0 0 ≤
      ENNReal.ofReal (3840/k) * stream k U 1 0 p 0 0 := by
  obtain ⟨_,_,_,j⟩ := r.evaluate a (by decide) (by decide) h
  obtain ⟨F,e,b⟩ := read_three x y
  exact ⟨F,e,j.visible h e b g⟩

end Grove
end HH
