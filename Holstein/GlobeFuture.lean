module

public import Holstein.GlobeEqual
public import Holstein.GlobeGather
public import Holstein.WaveWeight

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Globe

open scoped ENNReal
open Period Z8 Wave Glow
variable {d L r R : ℕ} {x y z : Sites d L}
variable {l j o : List (Sites d L)} {u : Sites d L → ℝ} {F G : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {k m R₀ : ℝ}
variable {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
variable {A B C D : Finset (Roads d L)} {H : Glow.Field d L} {W : Glow.Field d L → ℝ}
    {s t δ : ℝ} {o' : List (Glow.Field d L)}
    {ι : Type} [Fintype ι] [Nonempty ι] {T : ι → Glow.Field d L → ℝ}
variable {N : ℕ} {b : Bool} [NeZero L]

omit [NeZero L] in
theorem combine (k : ℝ) {J : Glow.Field d L} (e : inner ℝ G H = 0)
    (f : inner ℝ G J = 0) (U : Glow.Field d L → ℝ) :
    drift k F G (drift k H J U) = drift k (F+H) (G+J) U := by
  funext x
  simp only [drift,Wave.base,norm_add_sq_real,inner_add_right,inner_add_left,e,f,add_assoc]
  ring

theorem Patch.future (a : Patch A l F G U) (p : Reserve I k m P B δ U) (h : flat univ ≤ I)
    (q : Elastic U k R₀) (y : 0 ≤ R₀) {O : Glow.Field d L → ℝ≥0∞}
    (s : Continuous O) (c : Blind (layer l) O) (f : ∀ x, O x ≠ ⊤)
    (H : Glow.Field d L) {J : Glow.Field d L} (e : J ∈ spanOn Aᶜ) (X : Glow.Field d L) :
    observe (drift k H J (settle l k F G U)) O X =
      ∑ b, observe (drift k (H+turn F b) (J+turn G b) U) O X := by
  have r (Y : Glow.Field d L) (t : Y ∈ spanOn A) : inner ℝ J Y = 0 := by
    rw [real_inner_comm,off_inner t e]
  have t := a.integral p h q y (adjust_cont s k H J)
    (adjust_blind c k H (fun _ u => r _ (a.sub u))) (adjust_finite f k H J)
  unfold observe at t ⊢
  rw [test_drift,t]
  refine sum_congr rfl fun b _ => ?_
  rw [← combine k (r _ (turn_mem a.f b)) (r _ (turn_mem a.g b)),test_drift]
  rfl

end Globe
end HH
