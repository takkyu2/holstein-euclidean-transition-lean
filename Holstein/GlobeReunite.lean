module

public import Holstein.GlobeReserve
public import Holstein.GlobePrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Globe

open scoped ENNReal
open Period Z8 Wave Glow
variable {d L r R : ℕ} {a x y z : Sites d L} {i j k : Fin d}
variable {l j o : List (Sites d L)} {u : Sites d L → ℝ} {F G : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {k m R₀ : ℝ}
variable {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
variable {A B C D : Finset (Roads d L)} {H : Glow.Field d L} {W : Glow.Field d L → ℝ}
    {s t δ : ℝ} {o' : List (Glow.Field d L)}
    {ι : Type} [Fintype ι] [Nonempty ι] {T : ι → Glow.Field d L → ℝ}

variable [NeZero L]

def charge (A : Finset (Roads d L)) (R₀ : ℝ) (v : Glow.Field d L) :=
  8*R₀^2 * ‖cut (flat A) v‖^2

theorem new_penalty (p : Penalty I P) (A : Finset (Roads d L)) (R₀ : ℝ) :
    Penalty (I ⊓ flat A) (fun v => P v + charge A R₀ v) := by
  have q := cut_off (flat A) (8*R₀^2) (by positivity)
  exact p.add ⟨q.nn,q.scales,fun _ _ h => q.same _ _ h.2⟩ inf_le_left

theorem regroup (p : ∀ i, Reserve I k m P B δ (T i)) (g : Disjoint B A)
    (a : Admits I A) (e : ∀ i, Near A U (T i))
    (u : 0 ≤ s) (y : 0 ≤ R₀) (j : 2*s^2 ≤ δ)
    (q : ∀ i, Lip (spanOn A) (base k) (T i) R₀)
    (f : ∀ i j, Lip (I ⊓ flat A) (T i) (T j) s) :
    Reserve (I ⊓ flat A) k m (fun v => P v + charge A R₀ v) (B ∪ A) δ (unite T) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨new_penalty (p i).valid A R₀,(p i).err,(p i).allowance,(p i).strong,
    sum_lines fun a => (p a).lines,?_,fun v => merge_upper (fun a => (p a).hi v)⟩
  intro v x
  have h : Wave.Close T v (s*‖limitTo A v‖+(R₀+R₀)*‖cut (flat A) v‖) :=
    fun l r w => ((e r).revert.trans (e l)).price (f r l) a ((q r).symm.trans (q l)) u
      (add_nonneg y y) w v
  have r : ‖limitTo (B ∪ A) v‖^2 = ‖limitTo B v‖^2+‖limitTo A v‖^2 := by
    rw [part_sq,part_sq,part_sq,sum_union g]
  refine le_trans ?_ (merge_lower (fun a => (p a).lo v) h x)
  rw [r,charge]
  linarith only [sq_nonneg (s*‖limitTo A v‖-2*R₀*‖cut (flat A) v‖),
    mul_le_mul_of_nonneg_right j (sq_nonneg ‖limitTo A v‖)]

end Globe
end HH
