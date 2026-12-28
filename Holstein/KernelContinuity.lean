module

public import Holstein.HeatShift

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

variable {T : Type} {l : Filter T} {Y : T → Type} [∀ p, Fintype (Y p)]
    [∀ p, DecidableEq (Y p)] {A B : ∀ p, Op (Y p)} {r s δ : T → ℝ} {R : ℝ}

theorem continuity (a : ∀ p, (A p)ᵀ = A p) (b : ∀ p, (B p)ᵀ = B p)
    (ha : Tendsto (fun p => sumZ (A p) (r p)) l (𝓝 R))
    (hb : Tendsto (fun p => sumZ (B p) (s p)) l (𝓝 R))
    (hd : Tendsto δ l (𝓝 0)) (h : ∀ p, Dom (A p) (B p) (r p) (s p) (δ p)) :
    Close l (fun p => complexify (kernel (A p) (r p))) (fun p => complexify (kernel (B p) (s p))) := by
  let M := fun p => squareRoot (A p) (r p)
  let N := fun p => squareRoot (B p) (s p)
  have e := (ha.add hb).sub (((hd.neg.div_const 2).rexp.mul ha).const_mul 2)
  rw [neg_zero,zero_div,Real.exp_zero,one_mul,show R+R-2*R=0 by ring] at e
  have f : Tendsto (fun p => ∑ i, mass (M p i - N p i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
      (fun _ => sum_nonneg fun _ _ => mass_nonneg _)
      (fun p => hs_shift (a p) (b p) (h p))
  have u : Tendsto (fun p => ∑ i, mass (M p i)) l (𝓝 R) :=
    ha.congr fun p => (mass_root (a p) (r p)).symm
  have v : Tendsto (fun p => ∑ i, mass (N p i)) l (𝓝 R) :=
    hb.congr fun p => (mass_root (b p) (s p)).symm
  exact (close_hs u v f).rewrite
    (fun p => congrArg complexify (squared (a p) (r p)))
    (fun p => congrArg complexify (squared (b p) (s p)))

theorem both_sides [∀ p, Nonempty (Y p)] (a : ∀ p, (A p)ᵀ = A p)
    (b : ∀ p, (B p)ᵀ = B p)
    (ha : Tendsto (fun p => sumZ (A p) (r p)) l (𝓝 R))
    (hd : Tendsto δ l (𝓝 0)) (h : ∀ p, Dom (A p) (B p) (r p) (s p) (δ p))
    (k : ∀ p, Dom (B p) (A p) (s p) (r p) (δ p)) :
    Close l (fun p => complexify (kernel (A p) (r p))) (fun p => complexify (kernel (B p) (s p))) := by
  apply continuity a b ha _ hd h
  have u := hd.rexp.mul ha
  have v := hd.neg.rexp.mul ha
  rw [Real.exp_zero,one_mul] at u
  rw [neg_zero,Real.exp_zero,one_mul] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le v u (fun p => ?_)
    (fun p => comparison (b p) (a p) (k p))
  dsimp only
  rw [Real.exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact comparison (a p) (b p) (h p)

end Word
end HH
