module

public import Holstein.GlobePatch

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

variable (a : Patch A l F G U) (p : Reserve I k m P B δ U) (h : flat univ ≤ I)
include a p h

theorem Patch.gather (d₀ : 1 ≤ d) (d₁ : d ≤ 3)
    (b : Disjoint B A) (u : Admits I A) (f : F ∈ I)
    (z : ∀ i j, Shells I (offer k F G U i) (offer k F G U j) N A (poles l))
    (y : 0 < m+δ) (w : 16*(m+δ) ≤ k)
    (t : 2*(12*k*(‖F‖+‖G‖)/2^N)^2 ≤ δ) (e : Lip (spanOn A) (base k) U R₀)
    (o : 0 ≤ R₀) (r : R₀+k*(‖F‖+‖G‖) ≤ s) :
    Reserve (I ⊓ flat A) k m (fun v => P v + charge A s v) (B ∪ A) δ (settle l k F G U) := by
  have i : 0 ≤ k := by linarith only [y,w]
  have q : 0 ≤ s := le_trans (by positivity) r
  have j : layer l ≤ I ⊓ flat A := le_inf ((layer_le l _).trans h) (layer_le l A)
  have n (b : Bool) : Reserve I k m P B δ (offer k F G U b) :=
    p.move (turn F b) (turn G b)
  refine regroup (fun c => (n c).restore_of (j.trans inf_le_left) a.indep
    (a.sub.trans (to_off b.symm))) b u (a.changes p h) (by positivity) q t
    (fun c => (a.cost p h (Subset.refl _) o e c).grow r) fun i j' => ?_
  exact ((from_shells d₀ d₁ (z i j')).estimate (n i).profile (n j').profile
    j a.indep (by positivity) y w (offer_lip p.profile f G i j')).clean

end Globe
end HH
