module

public import Holstein.SeaClass

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sea

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}

def index (d L : ℕ) : (Roads d L → ℤ) ≃ Loop.Chain d L ℤ where
  toFun n i x := -(n (x,i))
  invFun u e := -(u e.2 e.1)
  left_inv n := by funext e;simp
  right_inv u := by funext i x;simp

def spread (k : ℝ) (U : Glow.Field d L → ℝ) (G : Glow.Field d L)
    (O : Glow.Field d L → ℝ≥0∞) (D : Glow.Field d L) :=
  ∑' σ : Roads d L → Bool, ∑' n : Roads d L → ℤ,
      layerTerm k U O (polar G σ) (index d L n) D

theorem classify (a : periodic O) (e : Continuous O) (h : Continuous U)
    (k : ℝ) (J D : Glow.Field d L) :
    (∑' q, massAt k U O D J q) =
      ∑' n : Roads d L → ℤ, circle (axes d L) (layerTerm k U O J (index d L n)) D := by
  simp_rw [mass_chart a e h]
  rw [(index d L).tsum_eq (fun u => circle (axes d L) (layerTerm k U O J u) D)]
  exact tsum_fiberwise (fun u => circle (axes d L) (layerTerm k U O J u) D) Loop.C

omit [NeZero L] in
theorem measured_spread (e : Continuous O) (h : Continuous U)
    (k : ℝ) (G : Glow.Field d L) : Measurable (spread k U G O) :=
  Measurable.tsum fun _ => Measurable.tsum fun _ => layer_cont h e _ _ _

theorem lift (a : periodic O) (e : Continuous O) (h : Continuous U)
    (k : ℝ) (G D : Glow.Field d L) :
    Flip.bare k U G O D = circle (axes d L) (spread k U G O) D := by
  let f (σ : Roads d L → Bool) (n : Roads d L → ℤ) :=
    layerTerm k U O (polar G σ) (index d L n)
  have m (σ n) : Measurable (f σ n) := layer_cont h e _ _ _
  have y : circle (axes d L) (spread k U G O) D =
      ∑' σ, ∑' n, circle (axes d L) (f σ n) D := by
    refine (circle_tsum (H:=fun σ Y => ∑' n, f σ n Y) _
      (fun σ => Measurable.tsum (m σ)) D).trans ?_
    exact tsum_congr fun σ => circle_tsum _ (m σ) _
  refine Eq.trans ?_ y.symm
  unfold Flip.bare
  rw [tsum_prod',tsum_comm]
  exact tsum_congr fun σ => classify a e h k (polar G σ) D

end Sea
end HH
