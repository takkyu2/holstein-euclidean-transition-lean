module

public import Holstein.GroveForceBound
public import Holstein.GroveTrio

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

theorem Safe.off (a : Safe S M) (h : J ∈ spanOn (foot M)) : J ∈ joint S := by
  intro B b
  obtain ⟨z,r,v,_,g⟩ := a B b
  refine ⟨fun _ => 0,fun e u => ?_⟩
  rw [grad_eval,sub_zero]
  apply on_iff.mp h
  intro w
  have t := g e.1 (mem_product.mp w).1
  rw [Loop.reverse] at t
  have j := (mem_filter.mp (v u)).2
  omega

theorem Plan.ratio (q : Plan k M p) (s : Seed (regions M p) u k U)
    (d₀ : 1 ≤ d) (d₁ : d ≤ 3) (h : 1024 ≤ k)
    (e : J ∈ spanOn (foot M)) (f : ∀ x ∉ M, ∀ i j, curl H x i j = 0)
    (v : Glow.Field d L) :
    (1+gain k v-rebate k J H v (taxes u p v)) *
        (partition k U p H J v+partition k U p H J (-v)) ≤
      2*partition k U p H J 0 := by
  obtain ⟨_,_,_,j⟩ := q.evaluate s d₀ d₁ h
  simpa only [Pi.zero_apply,zero_add] using j.ratio e (j.safe.accept f) v

end Grove
end HH
