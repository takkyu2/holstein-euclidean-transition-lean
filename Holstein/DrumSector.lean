module

public import Holstein.DrumReturn

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}
open Wave
variable {Q : Glow.Field 2 L → ℝ} {H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ}

variable {ω : Fin 2 → ℤ} {d m₀ : ℝ}

theorem Scene.sector (s : Scene p S k Q U) (q : Family S H) (a : Spaced x y (n+1))
    (u : Clear p (n+1) x) (w : Clear p (n+1) y) (g : z ∉ band (n+1) x y)
    (v : 0 < d) (m : RMS (law (poles (roots z)) U 0)
      (avg (poles (band (n+1) x y)) U (batch H (n+1) x y)) d) (ω : Fin 2 → ℤ) :
    ‖amp (poles (roots z)) U (batch (reset H (seam L ω)) (n+1) x y) (seam L ω)‖ ≤
      exp (-(4*‖Rail.wind L ω‖^2)) * normZ (poles (roots z)) U 0 * d := by
  obtain ⟨F,i,t⟩ := a.wide.mask (Rail.wind_curl ω)
  obtain ⟨r,e⟩ := Rail.wind_seam L ω
  have h : seam L ω - F ∈ flat univ := by
    have y : grad r ∈ flat univ := ⟨r,fun _ _ => rfl⟩
    rw [seam,e,show Rail.wind L ω + grad r - F = grad r - (F-Rail.wind L ω) by abel]
    exact (flat univ).sub_mem y (layer_le _ _ i.1)
  obtain ⟨f,h₁⟩ := h
  have e₁ : seam L ω = F + grad f := by
    rw [add_comm,← sub_eq_iff_eq_add];ext j;exact h₁ _ (mem_univ _)
  have y₁ : grad f ∈ space (poles (roots z)) := by
    rw [show space (poles (roots z)) = flat univ from entire _]
    exact ⟨f,fun _ _ => rfl⟩
  have r₀ := s.ready (roots_proper z)
  have j := s.ready a.valid
  have c := q.basic.reset_cap (seam L ω) (n+1) x y
  obtain ⟨o,l⟩ := last_sites g (band_nodup ..)
  rw [show amp (poles (roots z)) U (batch (reset H (seam L ω)) (n+1) x y) (seam L ω) =
      amp (poles (roots z)) U
        (avg (poles (band (n+1) x y)) U (batch (reset H (seam L ω)) (n+1) x y)) F by
    conv => lhs;arg 4;rw [e₁]
    rw [r₀.amp_slip y₁,amp,amp,tower r₀ j l c]]
  refine r₀.tilt (c.after j) (s.stable.hi F) v ?_ (s.double z i)
  have b := c.after j
  have o₁ : Cap (fun X => avg (poles (band (n+1) x y)) U
      (batch (reset H (seam L ω)) (n+1) x y) (F+X)) 1 :=
    ⟨b.cont.comp (continuous_const.add continuous_id),fun _ => b.le _⟩
  refine o₁.rms r₀ 0 v.le ?_
  simp only [s.gauge q a u w e₁ t,norm_mul,spin_norm,one_mul]
  exact m.le

theorem Scene.sector_all (s : Scene p S k Q U) (q : Family S H) (a : Spaced x y n)
    (g : z ∉ band n x y) (e : slack n ≤ m₀) (m : RMS (law (poles (roots z)) U 0)
      (avg (poles (band n x y)) U (batch H n x y)) (11/10*m₀ + bill p n x y))
    (ω : Fin 2 → ℤ) :
    ‖amp (poles (roots z)) U (batch (reset H (seam L ω)) n x y) (seam L ω)‖ ≤
      exp (-(4*‖Rail.wind L ω‖^2)) * normZ (poles (roots z)) U 0 *
        (11/10*m₀ + bill p n x y) := by
  have i := (slack_pos n).trans_le e
  by_cases h : 1 ≤ 11/10*m₀ + bill p n x y
  · exact ((s.ready (roots_proper z)).amp_norm (q.basic.reset_cap _ _ _ _) _).trans
      (mul_le_mul (s.smaller z ω) h zero_le_one (mul_pos (exp_pos _) (normZ_pos ..)).le)
  cases n with
  | zero =>
    norm_num [slack,unit] at e
    linarith only [h,e,bill_nn p 0 x y]
  | succ n =>
    unfold bill at h
    exact s.sector q a (s.layout.clear (by linarith only [h,i,reserve_nn p (n+1) y]))
      (s.layout.clear (by linarith only [h,i,reserve_nn p (n+1) x])) g
      (by linarith only [i,bill_nn p (n+1) x y]) m ω

end Drum
end HH
