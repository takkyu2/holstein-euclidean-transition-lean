module

public import Holstein.GlowLayers

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8 Wave
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}
variable {F : Field d L}
variable {I J : Submodule ℝ (Field d L)} {l m : List (Field d L)}
    {U V : Field d L → ℝ} {A : Finset (Roads d L)}
variable {B C : Finset (Roads d L)} {p : ℝ}
variable {Γ : Submodule ℝ (Field d L)} {N : ℕ}
variable {ι : Type} [Fintype ι] [Nonempty ι] {G : ι → Field d L → ℝ}
    {k e s t : ℝ} {P : Field d L → ℝ}

theorem enclose (a : 1 ≤ d) (b : d ≤ 3)
    (p : ∀ i, Profile Γ k e P (G i)) (g : space l ≤ flat A) (b₀ : basis l)
    (f : ∀ i, Elastic (G i) k t) (w : 0 ≤ t) (c : ∀ i j, Lip Γ (G i) (G j) s)
    (u : 0 ≤ s) (g₀ : flat A ≤ Γ)
    (h : ∀ i j, Shells Γ (G i) (G j) N A l)
    (y : 0 < e) (r : 16*e ≤ k) (q : e+2*(s/2^N)^2 < k) :
    Profile (flat A) k (e+2*(s/2^N)^2) (fun v => P v + 8*t^2*‖cut (flat A) v‖^2)
      (fill l k (unite G)) ∧ Elastic (fill l k (unite G)) k t := by
  refine collect p g b₀ f w c u (fun i j => ?_) y r q
  simpa only [remove_inf g₀] using from_shells a b (h i j)

theorem confined (A : Finset (Roads d L)) (v : Field d L) :
    ‖cut (flat A) v‖ ≤ ‖limitTo A v‖ := by
  have g : limitTo A v - v ∈ flat A := by
    refine ⟨fun _ => 0,fun i e => ?_⟩
    rw [PiLp.sub_apply,val_on e,grad_eval,sub_zero,sub_self]
  simpa only [add_sub_cancel] using cut_min _ v g

end Glow
end HH
