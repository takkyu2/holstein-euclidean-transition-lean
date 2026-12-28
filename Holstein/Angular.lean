module

public import Holstein.PowerRead

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment


open Color
variable {c H x y r l : ℝ} {s : Cell.Spin} {h ℓ f : ℕ → ℝ} {ρ : Color → ℝ}
    {w : Text} {q : Visits}

theorem pole_support (x y : ℝ) (w : Text) (d : Moment.total w ≠ 0) :
    mono w (poleP x y) = 0 := by
  induction w with
  | nil => exact (d rfl).elim
  | cons a w ih =>
    rw [mono_cons]
    rw [total_cons] at d
    by_cases g : a.2.1 = a.2.2
    · have t : grade a = 0 := by simp [grade,g]
      rw [ih (by omega),mul_zero]
    have f : symbol a (poleP x y) = 0 := by
      simp only [symbol,ite_eq_right g,pick,poleP,Cell.pole]
      split <;> simp
    rw [f,zero_mul]

theorem band_limit (u : Law c f x y s ρ) (z : Legal q) (a : 0 < s.2)
    (d : demand q ≠ 0) :
    Tendsto (fun m => chrono c (f m) (band (Fin m) s.2 (demand q)) q)
      atTop (𝓝 (ρ sc * mono (bareList q) (plane s))) := by
  have b := power_read u z s.2 (decide (0 < demand q)) (demand q).natAbs []
    (by rw [band_degree,List.nil_append,demand,neg_add_cancel])
  have i : ratio s.2 (plane s) = 1 := by
    simp only [ratio,plane,add_halves,inv_mul_cancel₀ a.ne']
  have j (x y : ℝ) : ratio s.2 (poleP x y) = 0 := by simp [ratio,poleP,Cell.pole]
  have e : ratio s.2 (poleM x y) = 0 := j y x
  have n : (demand q).natAbs ≠ 0 := by omega
  simpa only [eval,List.map_nil,List.prod_nil,mul_one,List.nil_append,mix,e,j,i,
    zero_pow n,one_pow,zero_mul,mul_zero,zero_add,one_mul,band] using b

theorem selected (u : Law c f x y s ρ) (v : 3/4 ≤ wc x y) (a : 0 < s.2) (z : Legal q)
    (b : Color) :
    Tendsto (fun n => chrono c (f n) (term (Fin n) s.2 b (demand q)) q)
      atTop (𝓝 (ρ b * mono (bareList q) (tip x y s b))) := by
  by_cases d : demand q = 0
  · exact neutral_read u v z b d
  have h : Moment.total (bareList q) ≠ 0 := neg_ne_zero.mp d
  have k : mono (bareList q) (poleM x y) = 0 := pole_support y x _ h
  cases b with
  | sc => simpa only [term,ite_eq_right d,↓reduceIte,tip] using band_limit u z a d
  | cp =>
    simp [term,d,tip,pole_support x y _ h,chrono]
  | cm =>
    simp [term,d,tip,k,chrono]

theorem angular (u : Law c f x y s ρ) (v : 3/4 ≤ wc x y) (a : 0 < s.2) (z : Legal q)
    (b : Color) :
    Tendsto (fun n => chrono c (f n) (insertColor (Fin n) s.2 b) q)
      atTop (𝓝 (ρ b * mono (bareList q) (tip x y s b))) := by
  refine (selected u v a z b).congr' ?_
  filter_upwards [eventually_ge_atTop q.length] with n hn
  have g : demand q ∈ modes (Fintype.card (Fin n)) := by
    rw [Fintype.card_fin,in_modes]
    have := demand_le q
    omega
  rw [pick_band,ite_eq_left g]

end Phase
end HH
