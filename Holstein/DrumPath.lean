module

public import Holstein.DrumMargin

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge HH.Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {N L b : ℕ} [NeZero L] [NeZero N]
    {j : 2 ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites 2 L → Color} {D F : Glow.Field 2 L} {x y : Sites 2 L}
    {O : Glow.Field 2 L → ℝ≥0∞} {Q X : Finset (Sites 2 L)}
variable [NeZero S.m]
variable {P : Wall.Dist (Tri.Config 2 N L)}
open scoped Classical
open Keel

open Z8
variable {u w : ℝ} {D : Junction} {W : Gas.Activities 2 N L}

omit [NeZero N] in
theorem cost_le (i : 2 ≤ 3) (t : ∀ z : Tri.Config 2 N L, dark ρ₀ (paint z) ⊆ Tri.troubled w z)
    (P : Wall.Dist (Tri.Config 2 N L)) (q : Tri.Config 2 N L → Wall.Dist (Finset (Sites 2 L)))
    (x y : Sites 2 L) :
    cost ρ₀ P x y ≤ (P.extend q).prob (Tri.onNet i w x y) := by
  unfold cost
  rw [← Wall.Dist.extend_prob _ q]
  exact (P.extend q).prob_mono fun z _ a f g =>
    a f fun r h => g _ (mem_union_left _ (t z.1 h))

omit [NeZero N] [NeZero L] in
theorem dim (a : 0 < w) (z : Tri.Config 2 N L) :
    dark none (paint z) ⊆ Tri.troubled w z := by
  intro r h
  simp only [Tri.troubled,Tri.opposite,ite_eq_left a]
  exact h

theorem backdrop (p : Sheet.Panel 2 N L true S v) :
    SparsePath ρ₀ p.law := by
  have g (z : Tri.Config 2 N L) : dark ρ₀ (paint z) ⊆ Tri.troubled (Sheet.wind ρ₀ true) z := by
    cases ρ₀ with
    | none => exact dim (by norm_num [Sheet.wind,Macro.turn]) _
    | some a =>
      obtain rfl := (show true = a from p.view.choice)
      rw [bright]
      exact empty_subset _
  intro x y
  refine (cost_le p.hi g p.law p.draw x y).trans
    ((Sheet.walk p (slow_sep p.sizeL y) x y).trans ?_)
  refine le_trans ?_ (fade_sep x y)
  rw [Tri.fading,neg_sub]
  exact le_add_of_nonneg_left (by positivity)

theorem window_path (z : Tri.Rich D.c j W) (c : 1000000 ≤ D.c) (l : 3 ≤ L)
    (g : u ∈ zone (32*D.c)) (h : v ∈ zone (32*D.c)) (a : u < v)
    (r : Tri.Favor D.meet (Gas.remainder j W) u v) (m : 1 ≤ (L:ℝ)*|v-u|) :
    SparsePath none (Tri.law D.meet (Gas.remainder j W) v) := by
  have f (s : Tri.Config 2 N L) (B) :
      (z.marks h s).prob (fun A => B ⊆ A) ≤ (3*Wall.Web.dust)^B.card :=
    Gas.Net.draw_sparse ..
  intro x y
  refine (cost_le j (dim (sub_pos.mpr a)) _ (z.marks h) x y).trans
    ((Tri.network_bound _ le_rfl j c z.small g h r m f (slow_sep l y) x y).trans ?_)
  simpa only [Tri.fading,neg_sub] using fade_sep x y

def winter (c : ℝ) := 100000000 * feeMax^2 ≤ c

theorem winter.enough (D : Book ρ₀) (h : winter D.c) :
    cold (Arc.strength (temp D)) := by
  unfold cold Arc.strength Arc.α
  rw [temp_sq]
  unfold winter at h
  linarith only [Keel.lower D,h,D.positive]

end Drum
end HH
