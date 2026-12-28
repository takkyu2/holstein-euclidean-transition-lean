module

public import Holstein.WaveLayers

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → E → ℝ}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem add_common (F : ι → E → ℝ) (W : E → ℝ) :
    unite (fun i x => F i x + W x) = fun x => unite F x + W x := by
  funext x
  have y : total (fun i x => F i x + W x) x = total F x * exp (-W x) := by
    simp only [total,sum_mul,neg_add,exp_add]
  rw [unite,y,log_mul (total_pos ..).ne' (exp_pos _).ne',log_exp,unite];ring

theorem fill_gather (p : ∀ i, allowed l (F i)) (k : ℝ) :
    fill l k (unite F) = unite (fun i => fill l k (F i)) := by
  unfold fill
  rw [gather p]
  exact (add_common (fun i => reduce l (F i)) (fun x => k/2*‖(space l).starProjection x‖^2)).symm

theorem collect {N : ℕ} (p : ∀ i, Profile I k m P (F i)) (g : space l ≤ J) (b : basis l)
    (f : ∀ i, Elastic (F i) k R) (w : 0 ≤ R) (c : ∀ i j, Lip I (F i) (F j) s) (u : 0 ≤ s)
    (h : ∀ i j, Layers (F i) (F j) I N J l)
    (y : 0 < m) (r : 16*m ≤ k) (a : m+2*(s/2^N)^2 < k) :
    Profile J k (m+2*(s/2^N)^2) (fun v => P v + 8*R^2*‖cut J v‖^2) (fill l k (unite F)) ∧
      Elastic (fill l k (unite F)) k R := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have e := (h i i).nested
  have t := g.trans e
  have d (j) := (((p j).rigid t).law le_rfl b).1
  have z (j) := (f j).fill_of w (d j)
  rw [fill_gather d]
  exact ⟨reunite (fun j => (p j).fill_close t b) z e
    (fun j i => (h j i).estimate (p j) (p i) g b u y r (c j i))
    (by positivity) a,Elastic.soft_of z⟩

end Wave
end HH
