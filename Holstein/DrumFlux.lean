module

public import Holstein.DrumYoung
public import Holstein.RailWeight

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
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}
open Wave
variable {Q : Glow.Field 2 L → ℝ} {H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ}

variable {ω : Fin 2 → ℤ} {d m₀ : ℝ}

def seam (L : ℕ) [NeZero L] (ω : Fin 2 → ℤ) := Loop.lift (Loop.seam L ω)

@[simp] theorem seam_zero (L : ℕ) [NeZero L] : seam L 0 = 0 := by
  ext ⟨x,i⟩
  simp [seam,Loop.lift_val,Loop.seam]

theorem cold.min (q : cold k) : 1024 ≤ k := by
  have a : (4400:ℝ) ≤ feeMax := by unfold feeMax;linarith [Nat.cast_nonneg (α:=ℝ) spanRatio]
  have e := pow_le_pow_left₀ (by norm_num) a 2
  unfold cold at q
  linarith only [e,q]

theorem Scene.wind (s : Scene p S k Q U) (ω : Fin 2 → ℤ) :
    Rail.wind L ω ∈ joint S := by
  intro A h
  obtain ⟨a,t,u⟩ := s.pack A h
  have l := s.layout.size _ t
  have e := s.layout.rank _ t
  have := patch_small (n:=a.n) (by omega)
  exact flat_le u (Loop.in_flat (by omega) (fun i j x _ => Rail.wind_curl _ x i j))

theorem Scene.cost (s : Scene p S k Q U) (z : Sites 2 L)
    (t : F - Rail.wind L ω ∈ flat univ) (r : ℝ) :
    (k-k/16)*‖Rail.wind L ω‖^2*r^2 ≤
      2*(reduce (poles (roots z)) U (r • F) - reduce (poles (roots z)) U 0) := by
  have q : F ∈ joint S := by
    simpa using (joint S).add_mem (joint_le S t) (s.wind ω)
  have e : space (poles (roots z)) = flat univ := entire z
  have i := cut_zero t
  rw [cut_sub,Rail.wind_fixed,sub_eq_zero] at i
  have y := (s.stable.rigid le_rfl).after (along_joint _ _)
    (s.ready (roots_proper z)).good q r 0
  rw [e,i,chord,zero_add,zero_sub,s.even.reduce_of _ _] at y
  linarith only [y]

theorem Scene.smaller (s : Scene p S k Q U) (z : Sites 2 L) (ω : Fin 2 → ℤ) :
    normZ (poles (roots z)) U (seam L ω) ≤
      exp (-(4*‖Rail.wind L ω‖^2))*normZ (poles (roots z)) U 0 := by
  have a := s.cost z (ω:=ω) (F:=Rail.wind L ω) (by simp) 1
  obtain ⟨f,h⟩ := Rail.wind_seam L ω
  have u : grad f ∈ space (poles (roots z)) := by
    rw [show space (poles (roots z)) = flat univ from entire _]
    exact ⟨f,fun _ _ => rfl⟩
  rw [normZ,normZ,seam,h,slides _ u,← Real.exp_add,Real.exp_le_exp]
  rw [one_smul] at a
  linarith only [a,sq_nonneg ‖Rail.wind L ω‖,
    mul_le_mul_of_nonneg_right s.stiff.min (sq_nonneg ‖Rail.wind L ω‖)]

theorem Scene.double (s : Scene p S k Q U) (z : Sites 2 L)
    (t : Fits (poles j) (Rail.wind L ω) F) :
    normZ (poles (roots z)) U (F+F) ≤
      exp (-((k+k/16)*‖F‖^2 + 2*(4*‖Rail.wind L ω‖^2)))*normZ (poles (roots z)) U 0 := by
  have a := s.cost z (layer_le j univ t.1) 2
  rw [two_smul] at a
  have b : ‖F‖^2 ≤ ‖Rail.wind L ω‖^2+‖Rail.wind L ω‖^2/64 :=
    t.2.trans (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (shrink_cut _ _) 2) _)
  rw [normZ,normZ,← Real.exp_add,Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left b (show 0 ≤ k by linarith only [s.stiff.min])
  linarith only [a,h,sq_nonneg ‖Rail.wind L ω‖,
    mul_le_mul_of_nonneg_right s.stiff.min (sq_nonneg ‖Rail.wind L ω‖)]

end Drum
end HH
