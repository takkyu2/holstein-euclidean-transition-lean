module

public import Holstein.SectionCorner

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix

open Macro Wall Wall.Model Tri

variable {d m N : ℕ} [NeZero m] {c H x y k u t : ℝ} {s : Cell.Spin}

def atSection (d m : ℕ) [NeZero m] (c t h : ℝ) (n K : ℕ) :=
  Flow.logZ (ham K (wire d m (n+3)) t (field m t h)) (beta c m t) / size (Z8.Box d (n+3))

theorem sections_limit (d m : ℕ) [NeZero m] (n : ℕ) (t h : ℝ) (p : 1 ≤ beta c m t) :
    Tendsto (atSection d m c t h n) atTop (𝓝 (perCell d m c t h n)) := by
  have s : vol (Index d m (n+3)) = 2*m*size (Z8.Box d (n+3)) := by
    simp only [vol,size,Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    ring
  have i := (Flow.log_limit (budget d m (show 3 ≤ n+3 by omega)) p t (field m t h)).div_const
    (size (Z8.Box d (n+3)))
  rw [perCell,press,Heat.free,s]
  have b : 0 < beta c m t := zero_lt_one.trans_le p
  have l := size_pos (Z8.Box d (n+3))
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  convert i using 2
  · rfl
  · field_simp

theorem from_sections [NeZero N] (p : Meeting c H x y s) (hc : 1000000 ≤ c)
    (i : 2 ≤ d) (v : d ≤ 3) (hm : 100000 ≤ m) (ht : 0 < t)
    (hb : 1 ≤ beta c m t) (b : 1 ≤ k)
    (matchZ : ∀ n, ∀ᶠ K in atTop, ∃ E : Correction d N (phaseIndex n+3), ∃ a : ℝ,
      Tri.Small c E ∧ ∀ u ∈ zone (32*c),
        atSection d m c t (tunedField (Fin m) c k (jump x y s) u) (phaseIndex n) K =
          (ensemble p E u).pressure + a + (2*zc x y/jump x y s)*u) :
    ∃ u ∈ Wall.Model.middle (32*c),
      DensityStep d m c t (atTilt m c k t (jump x y s) u) (zc x y) s.1 := by
  let line := fun u => (2*zc x y/jump x y s)*u
  let tune := tunedField (Fin m) c k (jump x y s)
  let f := fun n u => perCell d m c t (tune u) (phaseIndex n) - line u
  let B := 1+rangeField (32*c)
  let R := fun n => Wall.Model.allowance (Tri.Spin N) B / (↑(phaseIndex n+3:ℕ):ℝ)
  have z : Tendsto R atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
      ((tendsto_add_atTop_nat 3).comp phase_large))
  have g (u : ℝ) (_ : u ∈ zone (32*c)) : Tendsto (fun n => f n u) atTop
      (𝓝 (residual d m c k t (jump x y s) (zc x y) u)) :=
    ((perCell_limit d m t (tune u) hb).comp phase_large).sub_const _
  have b₀ : 0 ≤ 32*c := by linarith
  have l (n : ℕ) : ∃ y ∈ Wall.Model.middle (32*c), Ridge (f n) (32*c) y
      (tolerance c + tolerance c) (2*R n) := by
    refine Fold.fix_corner (f:=fun K u =>
        atSection d m c t (tune u) (phaseIndex n) K - line u)
      b₀ (fun u _ => (sections_limit d m _ t (tune u) hb).sub_const _) ?_
    filter_upwards [matchZ n] with K h
    obtain ⟨E,a,w,h⟩ := h
    obtain ⟨u,j,r⟩ := (cubic p hc v w).point i v
    have q := (cubic p hc v w).field.core j
    refine ⟨u,j,fun x l => ?_⟩
    dsimp only [tune,line]
    rw [h x l,h u q,add_sub_cancel_right,add_sub_cancel_right,add_sub_add_right_eq_sub]
    exact r x l
  obtain ⟨u,j,r⟩ := ridge_limit b₀ g (by simpa only [mul_zero] using z.const_mul 2) l
  have a := location (k:=k) p (by linarith) hm (show u ∈ zone (32*c) by
    unfold zone rangeField;unfold Wall.Model.middle rangeField at j;constructor <;> linarith [j.1,j.2])
  refine ⟨u,j,latent p hc ht hb j ?_ r⟩
  exact mul_pos (scale_pos m ht) (by linarith only [(abs_le.mp a).1,b])

end Z8
end HH
