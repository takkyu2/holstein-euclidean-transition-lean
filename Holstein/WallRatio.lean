module

public import Holstein.WallFree

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype S]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {δ η K R w : ℝ} {p q : Dist (V → S)}

open scoped Classical

variable {f : V → V} {o : V} {labels : V → Phase.Color}

variable {r : Equiv.Perm S} {κ : ℝ} {P Q : (V → S) → Prop}

theorem equilibrium (h : ∃ x, P x) :
    M.payoff univ (boltz (M.energy univ) P h) = log (normZ (M.energy univ) P) := by
  simp only [payoff,info,cyl_full,boltz_exact]

theorem competitor (h : ∃ x, P x) (l : ∀ x, 0 < p.w x → P x) :
    M.payoff univ p ≤ log (normZ (M.energy univ) P) := by
  simp only [payoff,info,cyl_full]
  exact law_comparison p h l

omit [AddCommGroup V] in
theorem splice_support {x : V → S} (u : 0 < (splice p q A).w x) :
    ∃ y, 0 < q.w y ∧ Same Aᶜ x y := by
  have a : paste A x x = x := by ext i; simp [paste]
  have b := splice_mass p q A x x
  rw [a] at b
  rw [b] at u
  by_contra! h
  have v : cyl q Aᶜ x ≤ 0 := q.bound fun y l => by rw [ite_eq_right (h y l)]
  exact u.not_ge (mul_nonpos_of_nonneg_of_nonpos (cyl_nn ..) v)

theorem interface (h : M.Control K R η r) (v : M.Balanced δ w) (s : M.Strong K R δ η κ)
    (g : 0 ≤ δ) (l : ∀ x, Q x → M.Painted f labels x)
    (j : ∀ x y, Q y → Same (patch f o) x y → P x)
    (u : ∀ b : ∃ x, Q x, ∀ i, i ≠ o →
      M.Concentrated (patch f i) (labels i) δ (boltz (M.energy univ) Q b)) :
    normZ (M.energy univ) Q ≤
      exp (-((M.seam f).card:ℝ)*κ) * normZ (M.energy univ) P := by
  by_cases b : ∃ x, Q x
  · have e : ∃ x, P x := b.imp fun x t => j _ _ t (Same.refl _ x)
    have a : ∀ x, 0 < (boltz (M.energy univ) Q b).w x → M.Painted f labels x :=
      fun x z => l x ((supported _ b x).mp z)
    obtain ⟨z,t⟩ := M.drop h v s g a (u b)
    have i := t.trans (M.competitor e (by
      intro x hx
      obtain ⟨y,k,z'⟩ := splice_support hx
      rw [outside,compl_compl] at z'
      exact j x y ((supported _ b y).mp k) z'))
    rw [M.equilibrium] at i
    rw [← log_le_log_iff (normZ_pos _ b) (mul_pos (exp_pos _) (normZ_pos _ e)),
      log_mul (exp_pos _).ne' (normZ_pos _ e).ne',log_exp]
    linarith
  · rw [normZ_zero _ b]
    exact mul_nonneg (exp_pos _).le (normZ_nn ..)

end Model

end Wall
end HH
