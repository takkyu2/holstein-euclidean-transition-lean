module

public import Holstein.DrumHarmonic
public import Holstein.LoopLift

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}

open Wave

def pairBox (x y : Sites 2 L) (r : ℕ) := box x r ∪ box y r

def Quiet (A : Finset (Roads 2 L)) (h : Glow.Field 2 L → ℂ) :=
  ∀ F ∈ flat univ, (∀ e ∈ A, F e = 0) → ∀ w, h (w+F) = h w

theorem Quiet.up (d : Quiet A h) (u : A ⊆ B) : Quiet B h :=
  fun F t g => d F t (fun e n => g e (u n))

theorem curl_sub (F G : Glow.Field 2 L) (x : Sites 2 L) (i j : Fin 2) :
    curl (F-G) x i j = curl F x i j - curl G x i j := by
  simp only [curl,PiLp.sub_apply];ring

theorem exact_curl (g : F ∈ flat univ) (x : Sites 2 L) (i j : Fin 2) : curl F x i j = 0 :=
  flat_curl g i j (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)

structure Clearance (j : List (Sites 2 L)) (x y : Sites 2 L) (r : ℕ) : Prop where
  pos : 1 ≤ r
  size : 4*reach r < L
  gap : 6*r < sep x y
  inX : ∀ z, sep z x ≤ reach r → z ∈ j
  inY : ∀ z, sep z y ≤ reach r → z ∈ j

theorem Clearance.correct (q : Clearance j x y r) (c : ∀ z i k, curl F z i k = 0)
    (o : F ∈ (layer j)ᗮ) :
    ∃ G ∈ layer j, (∀ e ∈ pairBox x y r, G e = F e) ∧ ‖G‖ ≤ ‖F‖/8 := by
  have b : 2*(12*r)+1 < L := by
    have i := q.size;have := q.pos;unfold reach at i;omega
  obtain ⟨u,a,p,t,l⟩ := deep_piece q.pos q.size x (Loop.in_flat b
    (fun i k z _ => c z i k)) q.inX o (fun z _ => c z)
  obtain ⟨v,d,g,s,m⟩ := deep_piece q.pos q.size y (Loop.in_flat b
    (fun i k z _ => c z i k)) q.inY o (fun z _ => c z)
  refine ⟨u+v,(layer j).add_mem a d,?_,(norm_add_le _ _).trans (by linarith only [l,m])⟩
  intro e h
  have i := Loop.triangle x e.1 y
  rw [Loop.reverse x e.1] at i
  have w := q.gap
  rw [PiLp.add_apply]
  rcases mem_union.mp h with f|f
  · rw [s e (fun b => by have := (mem_filter.mp b).2;have := (mem_filter.mp f).2;omega),
      add_zero,p e f]
  rw [t e (fun b => by have := (mem_filter.mp b).2;have := (mem_filter.mp f).2;omega),
    zero_add,g e f]

theorem Clearance.mask (q : Clearance j x y r) (c : ∀ z i k, curl F z i k = 0) :
    ∃ G, Fits (poles j) F G ∧ ∀ e ∈ pairBox x y r, G e = 0 := by
  let A := layer j
  have h (z i k) : curl (cut A F) z i k = 0 := by
    rw [cut,curl_sub,c z i k,exact_curl (layer_le j _ (inside A F)),sub_self]
  obtain ⟨u,g,t,w⟩ := q.correct h (cut_orth A F)
  refine ⟨cut A F-u,⟨?_,?_⟩,fun e a => by rw [PiLp.sub_apply,t e a,sub_self]⟩
  · rw [sub_right_comm,← neg_sub F (cut A F)]
    exact A.sub_mem (A.neg_mem (cut_dif A F)) g
  have a := pow_le_pow_left₀ (norm_nonneg u)
    (w.trans (div_le_div_of_nonneg_right (shrink_cut _ _) (by norm_num))) 2
  change ‖cut A F - u‖^2 ≤ ‖cut A F‖^2 + _
  rw [norm_sub_sq_real,((A.mem_orthogonal' _).mp (cut_orth A F) _ g)]
  linarith only [a]

theorem Clearance.deflect (q : Clearance j x y r) (t : Quiet (pairBox x y r) h) (l : List (Sites 2 L)) :
    Deflect (poles l) (poles j) h := by
  intro F p
  have a := layer_le l univ p
  obtain ⟨G,v,w⟩ := q.mask (exact_curl a)
  have d := (flat univ).add_mem (layer_le j univ v.1) a
  rw [sub_add_cancel] at d
  exact ⟨G,v,t G d w⟩

end Drum
end HH
