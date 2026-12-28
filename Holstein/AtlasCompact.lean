module

public import Holstein.AtlasSeq
public import Holstein.KeelPrecision

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Atlas

open Word Matrix Heat Flow Macro Moment Port Sew Shard Wall.Model

variable {d m : ℕ} {ρ₀ : Option Bool} {D : Junction} {a : Bool}
    {c k t r u v x y : ℝ} {s : Cell.Spin} {h ℓ : ℕ → ℝ}


def Sharp (D : Book ρ₀) (m : ℕ) (t : ℝ) :=
  ∀ᶠ K in atTop, Keel.Tight ⟨D,m,K,t⟩

def Pointwise (a : Bool) (c : ℝ) (m : ℕ) (k : ℝ) :=
  ∃ R : Book (some a), R.c = c ∧ Fits R ∧ R.h m = k ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), Sharp R m t

theorem along (b : 1000000 ≤ D.c) {f : ℕ → ℕ} (p : StrictMono f) (g : Tendsto h atTop (𝓝 k))
    (l : k ∈ area) (t : Tendsto (fun n => turn a (mark D (f n) (h n))) atTop atTop) :
    ∀ᶠ n in atTop, Pointwise a D.c (f n) (h n) := by
  have q : ∃ R : Book (some a), R.c = D.c ∧ Fits R ∧ ∀ᶠ n in atTop, R.h (f n) = h n := by
    by_cases e : k = D.H
    · subst k;exact remote_seq D p g t
    let z := Function.extend f h (fun _ => k)
    have j : Tendsto z atTop (𝓝 k) := join_seq p g tendsto_const_nhds
    obtain ⟨R,u,d,w⟩ := beyond b l (side D p g t e) j
    exact ⟨R,u,d,Eventually.of_forall fun i => by rw [w];exact p.injective.extend_apply ..⟩
  obtain ⟨R,u,d,w⟩ := q
  filter_upwards [w,p.tendsto_atTop.eventually (Keel.precise R (u.symm ▸ b))] with n v y
  exact ⟨R,u,d,v,y⟩

theorem diagonal {P : ℕ → ℕ → ℝ → Prop}
    (t : ∀ n, ∃ m > n, ∃ k, P n m k) :
    ∃ f g : ℕ → ℕ, ∃ h : ℕ → ℝ, StrictMono f ∧ StrictMono g ∧ ∀ n, P (f n) (g n) (h n) := by
  choose u y using t
  choose k z using fun n => (y n).2
  let f := fun n : ℕ => u^[n] 0
  have v (n : ℕ) : f (n+1) = u (f n) := Function.iterate_succ_apply' ..
  have r : StrictMono f := strictMono_nat_of_lt_succ fun n => by rw [v];exact (y _).1
  exact ⟨f,fun n => f (n+1),k ∘ f,r,r.comp (show StrictMono (fun n : ℕ => n + 1) by intro a b j;dsimp;omega),fun n => by
    dsimp only [Function.comp_apply];rw [v];exact z _⟩

end Atlas
end HH
