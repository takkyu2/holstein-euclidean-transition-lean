module

public import Holstein.KuboEnvelope

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {A B : Op (Ion K)} {x y : Site X} {e : Edge X} {b : Bool}

def strip (w : Edge X → ℝ) (t β μ : ℝ) (K : ℕ) :=
  band (ham K w t μ) (annihilate X K) β

def toll (D t μ β : ℝ) := 2 + β*budgetPrice D t μ β

def squareAt (w : Edge X → ℝ) (t β μ : ℝ) (K : ℕ) :=
  Osc.moment (ham K w t μ) β (annihilate X K)

variable [Nonempty X] {s : ℝ}

theorem strip_lower (z : Budget w D) (h : 2 ≤ β) (t μ : ℝ) (K : ℕ)
    (i : s ∈ Set.Icc (0:ℝ) 1) :
    squareAt w t β μ K - toll D t μ β / vol X ≤ strip w t β μ K s := by
  have a := ham_sym K w t μ
  have u := complete a
  have p : 0 ≤ β := by linarith
  have v := vol_pos X
  have c : s*(1-s)*β ≤ β := by
    exact mul_le_of_le_one_left p ((mul_le_of_le_one_left
      (sub_nonneg.mpr i.2) i.2).trans (sub_le_self _ i.1))
  have l := (mul_le_mul_of_nonneg_left (same_time u β) i.1).trans
    (mul_le_of_le_one_left (by positivity) i.2)
  have r := (mul_le_mul_of_nonneg_left (normalized_gain z u h)
    (mul_nonneg (mul_nonneg i.1 (sub_nonneg.mpr i.2)) p)).trans
    (mul_le_mul_of_nonneg_right c (div_nonneg (nonnegative z h t μ) v.le))
  refine le_trans ?_ (compare a u (annihilate X K) β i)
  rw [squareAt,Osc.gibbs a u,toll,add_div,mul_div_assoc]
  linarith only [l,r]

theorem strip_bound (w : Edge X → ℝ) (t β μ : ℝ) (K : ℕ)
    (i : s ∈ Set.Icc (0:ℝ) 1) :
    |strip w t β μ K s| ≤ 2 :=
  band_bound (ham_sym ..) (annihilate_bound X K) β i

theorem square_limit {ρ C S : ℝ} (g : Gibbs w t β μ ρ C S) :
    Tendsto (squareAt w t β μ) atTop (𝓝 S) := by
  choose R h using fun k => exists_frame k w t
  have p := (g.2 R h).2.2.2
  simp only [SC_mass] at p
  exact p.congr fun k => (Osc.gibbs (ham_sym ..) ((h k).eigen μ) β (annihilate X k)).symm

end Kubo
end HH
