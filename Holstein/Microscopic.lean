module

public import Holstein.KernelContinuity

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

theorem Close.symm {T : Type} {l : Filter T} {Y : T → Type} [∀ p, Fintype (Y p)]
    {M N : ∀ p, COp (Y p)} (m : Close l M N) : Close l N M := by
  obtain ⟨c,g,p,d⟩ := m
  refine ⟨c,g,p,?_⟩
  filter_upwards [d] with x h
  refine ⟨h.2.1,h.1,fun F b f => ?_⟩
  rw [← neg_sub,Matrix.neg_mul,trace_neg,norm_neg]
  exact h.2.2 F b f

variable {X : Type} [Fintype X] [DecidableEq X] {w : Edge X → ℝ}
    {D h b u : ℝ}

def eps (X : Type) [Fintype X] (D h : ℝ) (p : ℝ × ℕ) :=
  allowance X D p.1 (p.1^2*h)

theorem eps_limit (X : Type) [Fintype X] (D h : ℝ) : Tendsto (eps X D h) joint (𝓝 0) := by
  unfold eps allowance
  simpa using ((vanishes.abs.const_mul (8*D)).add ((vanishes.pow 2).mul_const h).abs).mul_const
    (vol X)

def base (X : Type) [Fintype X] [DecidableEq X] (k : ℕ) : Op (Basis X k) :=
  diagonal energy

theorem base_sym (X : Type) [Fintype X] [DecidableEq X] (k : ℕ) :
    (base X k)ᵀ = base X k := diagonal_transpose _

theorem atom_dom (hw : Budget w D) (h : ℝ) (hu : 0 ≤ u) (p : ℝ × ℕ) :
    Dom (base X p.2) (microMat w h p) u u (u*eps X D h p) ∧
    Dom (microMat w h p) (base X p.2) u u (u*eps X D h p) := by
  have e (v : Vec (Basis X p.2)) (m : mass v = 1) :
      |ev v (base X p.2) - ev v (microMat w h p)| ≤ eps X D h p := atom_control hw m _ _
  constructor
  · intro v m
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (e v m)).1 hu]
  · intro v m
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (e v m)).2 hu]

theorem short [Nonempty X] (hw : Budget w D) (h : ℝ) (hu : 0 < u) :
    Close joint (fun p => complexify (kernel (microMat w h p) u))
      (fun p => complexify (kernel (base X p.2) u)) := by
  have e : Tendsto (fun p : ℝ × ℕ => sumZ (base X p.2) u) joint
      (𝓝 (partition w 0 0 u)) := by
    have a := (positive_limit hw hu 0 0).comp (tendsto_snd (f:=𝓝[>] (0:ℝ)))
    simpa only [joint,Function.comp_def,finite,base,sumZ,ham,zero_smul,sub_zero] using a
  have f := (eps_limit X D h).const_mul u
  rw [mul_zero] at f
  exact (both_sides (fun p => base_sym X p.2) (micro_sym w h) e f
    (fun p => (atom_dom hw h hu.le p).1) (fun p => (atom_dom hw h hu.le p).2)).symm

end Word
end HH
