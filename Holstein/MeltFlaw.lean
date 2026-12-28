module

public import Holstein.MeltCore
public import Holstein.MeltReduce

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}

theorem Smooth.flaw (s : Smooth k M R) (h : Rule b τ) (j : d ≤ 3) (r : I ⊆ foot M)
    (e : bounded G) (T : Finset (Roads d L)) (C : Finset (Sites d L))
    (σ : Roads d L → Bool) (X : Glow.Field d L) :
    let W := coreField C (centers (optionAt I T ∅) G) σ
    Wave.flaw (Arc.strength τ) (coolOff τ R I T C) (X-W) -
      Wave.flaw (Arc.strength τ) (energy τ R (optionAt I T ∅)) X ≤
        Trunk.rate b * Flip.count (crowd M T) C := by
  intro W
  have p : R (X-W) - R X ≤ ∑ i, |W i| := by
    simpa [sub_eq_add_neg] using (le_abs_self _).trans (s.lip X (-W))
  have f := sum_le_sum (s:=univ) (fun i _ => slip_lower h.pos I T C X G σ i)
  rw [← mul_sum] at f
  have u : 1 + Arc.length ≤ Trunk.rate b / 12 := by
    linarith only [h.first,rate_min b]
  rw [coolOff,split_slip,split_slip,add_sub_add_comm,← sum_sub_distrib]
  refine (add_le_add p f).trans ?_
  have y := core_sum j (held r T G) (bound_centers e _) C σ
  rw [← one_add_mul]
  have m := mul_le_mul u y (sum_nonneg fun i _ => abs_nonneg _)
    (show 0 ≤ Trunk.rate b/12 by linarith only [rate_min b])
  exact m.trans_eq (by ring)

theorem Smooth.scene (s : Smooth (Arc.strength τ) M R) (h : Rule b τ)
    (i : 2 ≤ d) (j : d ≤ 3) (z : 3 ≤ L) (r : I ⊆ foot M) (T : Finset (Roads d L)) (e : bounded G) :
    Scene b (Arc.strength τ) (crowd M T) (centers (optionAt I T ∅) G)
      (energy τ R (optionAt I T ∅)) (coolOff τ R I T) :=
  ⟨⟨h.cool,i,j,z⟩,held r T G,bound_centers e _,s.sound h subset_union_left _,
    fun _ => s.sound h subset_union_left _,s.flaw h j r e T⟩

end Melt
end HH
