module

public import Holstein.Shorten

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X] {w : Edge X → ℝ}
    {D h b u : ℝ}

theorem shift_time (hw : Budget w D) (h : ℝ) (hb : 0 < b) (hu : 0 ≤ u) :
    Close joint
      (fun p => complexify (kernel (microMat w h p) (b/p.1^2-u)))
      (fun p => complexify (kernel (microMat w h p) (b/p.1^2))) := by
  have q := (eps_limit X D h).const_mul u
  rw [mul_zero] at q
  have z := Z_limit hw h hb
  unfold jointZ at z
  have v := shifted_limit hw h hb hu
  unfold sumZ at v
  refine Close.symm ?_
  apply continuity (Y:=fun p : ℝ × ℕ => Basis X p.2)
    (A:=microMat w h) (B:=microMat w h) (r:=fun p => b/p.1^2) (s:=fun p => b/p.1^2-u)
    (micro_sym w h) (micro_sym w h) _ _ q (weaken hw h b hu)
      (R:=Z (Flow.spin w h) (frame (Flow.spin w h)) b)
  · exact z
  · exact v

def condensed (w : Edge X → ℝ) (h b : ℝ) (K : ℕ) :=
  pad (atomGround K) (kernel (Flow.spin w h) b)

theorem close_projection (hw : Budget w D) (h : ℝ) (hb : 0 < b) :
    Close joint
      (fun p => complexify (kernel (microMat w h p) (b/p.1^2)))
      (fun p => complexify (condensed w h b p.2)) := by
  let r := Z (Flow.spin w h) (frame (Flow.spin w h)) b
  have a : Tendsto (fun p : ℝ × ℕ => ∑ i, mass (root0 w h b p.2 i)) joint (𝓝 r) := by
    simp_rw [root0,pad_mass (atoms _),root_mass (complete (spin_sym w h)).1]
    exact tendsto_const_nhds
  have c : Tendsto (fun p : ℝ × ℕ => ∑ i, mass (expRoot w h b p i)) joint (𝓝 r) := by
    simp_rw [expRoot,root_mass (complete (micro_sym w h _)).1]
    exact Z_limit hw h hb
  have q := close_hs a c (root_convergence hw h hb)
  apply Close.symm
  refine q.rewrite (fun p => ?_) (fun p => ?_)
  · unfold root0 condensed
    rw [← pad_mul (atoms _),← squared (spin_sym w h)]
    rfl
  · unfold expRoot
    rw [← squared (micro_sym w h p)]
    rfl

theorem long (hw : Budget w D) (h : ℝ) (hb : 0 < b) (hu : 0 ≤ u) :
    Close joint
      (fun p => complexify (kernel (microMat w h p) (b/p.1^2-u)))
      (fun p => complexify (condensed w h b p.2)) :=
  (shift_time hw h hb hu).trans (close_projection hw h hb)

end Word
end HH
