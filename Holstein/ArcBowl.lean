module

public import Holstein.ArcCurve

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem G_half (w : x < y) (H : ∀ z ∈ Set.Ioo x y, k ≤ bend z) :
    k*((x-y)/2)^2 ≤ G x + G y - 2*G ((x+y)/2) := by
  let u := (x+y)/2
  have j : x < u := by unfold u;linarith
  have l : u < y := by unfold u;linarith
  have d (z : ℝ) : HasDerivAt (fun r => G r-k/2*r^2) (grad z-k*z) z := by
    convert (G_der z).sub (((hasDerivAt_id' z).pow 2).const_mul (k/2)) using 1
    norm_num;ring
  obtain ⟨a,p,A⟩ := slope d j
  obtain ⟨b,q,B⟩ := slope d l
  obtain ⟨c,r,C⟩ := slope grad_der (p.2.trans q.1)
  have t := mul_le_mul_of_nonneg_right (H c ⟨p.1.trans r.1,r.2.trans q.2⟩)
    (sub_nonneg.mpr (p.2.trans q.1).le)
  have v : grad a-k*a ≤ grad b-k*b := by linarith only [C,t]
  have h := mul_le_mul_of_nonneg_right v (sub_nonneg.mpr j.le)
  unfold u at A B h
  linarith only [A,B,h]

theorem G_pair (x y k : ℝ) (H : ∀ z, |z| ≤ max |x| |y| → k ≤ bend z) :
    k*((x-y)/2)^2 ≤ G x + G y - 2*G ((x+y)/2) := by
  have p (a b z : ℝ) (t : z ∈ Set.Ioo a b) : |z| ≤ max |a| |b| := by
    rw [abs_le]
    exact ⟨by linarith [t.1,le_max_left |a| |b|,neg_le_abs a],
      t.2.le.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  rcases lt_trichotomy x y with w|rfl|w
  · exact G_half w fun z h => H z (p _ _ _ h)
  · rw [sub_self,show (x+x)/2 = x by ring];linarith
  have a := G_half (k:=k) w (fun z h => H z (by rw [max_comm];exact p _ _ _ h))
  rw [add_comm y x] at a
  linarith only [a]

end Arc
end HH
