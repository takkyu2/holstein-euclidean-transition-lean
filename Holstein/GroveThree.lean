module

public import Holstein.GroveBulk
public import Holstein.SpreadDual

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

def reads (x y : Sites d L) (F : Glow.Field d L) := ∀ f, inner ℝ F (grad f) = f x - f y

theorem read_three (x y : Sites 3 L) :
    ∃ F, reads x y F ∧ ‖F‖ ≤ 30 := by
  obtain ⟨F,g⟩ := Spread.three x y
  refine ⟨F,fun f => ?_,g.bound⟩
  rw [Spread.parts]
  simp [g.law,Spread.point,sub_mul,sum_sub_distrib]

theorem reads.quiet (t : reads x y F)
    (i : outer a.n ≤ sep x a.z) (j : outer a.n ≤ sep y a.z) :
    Quiet a (Wave.defect F) := by
  intro l u w v h
  obtain ⟨g,rfl,f⟩ := layer_mem h
  rw [Wave.defect,Wave.defect,inner_add_right,t g,f x (fun e => i.not_gt (u x e)),
    f y (fun e => j.not_gt (u y e)),sub_zero,add_zero]

theorem Result.coherent {Q : Glow.Field d L → ℝ} (r₀ : Result M p u k P U S Q V)
    (b : ‖F‖^2 ≤ 2*(k-k/16)*s) (j : 0 ≤ s) (t : s ≤ 1)
    (q : ∀ a ∈ p, Quiet a (Wave.defect F)) :
    stream k U (Wave.defect F) 0 p 0 0 ≤ ENNReal.ofReal (8*s) * stream k U 1 0 p 0 0 := by
  rw [r₀.volume,r₀.view (defect_cont F) (defect_fin F) q]
  obtain ⟨_,_,g⟩ := r₀.elastic
  exact r₀.rigid.defect_bound r₀.even axes_good _ b j t g.cont

end Grove
end HH
