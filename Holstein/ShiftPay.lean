module

public import Holstein.WindowEnergy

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

omit [Fintype V] [DecidableEq V] [Fintype S] in
theorem shift_shift (x : V → S) (i g : V) :
    shiftSite i (shiftSite g x) = shiftSite (g+i) x := by
  funext j; simp [shiftSite,add_assoc]

omit [Fintype S] in
theorem full_shift (g : V) (x : V → S) :
    M.energy univ (shiftSite g x) = M.energy univ x := by
  rw [M.full_energy,M.full_energy]
  exact Fintype.sum_equiv (Equiv.addLeft g) _ _ fun i => by rw [shift_shift];rfl

theorem pay_shift (g : V) (p : Dist (V → S)) :
    M.payoff univ (shiftLaw g p) = M.payoff univ p := by
  have u : shiftSet g univ = univ := by ext; simp [mem_shift]
  rw [payoff,payoff,shift_entropy,u,shiftLaw,Dist.pushed]
  exact congrArg (_ + ·) (p.eq fun x _ => M.full_shift g x)

theorem concentrated_shift (h : M.Concentrated univ a δ p) (g : V) :
    M.Concentrated univ a δ (shiftLaw g p) := by
  intro i _
  rw [shiftLaw,Dist.push_prob]
  exact h (g+i) (mem_univ _)

omit [Fintype S] in
theorem cover_energy (D : Finset V) (x : V → S) :
    D.card * M.energy univ x ≤ ∑ g, M.energy D (shiftSite g x) := by
  calc
    _ = ∑ i ∈ D, ∑ g, M.siteReturn (shiftSite i (shiftSite g x)) := by
      rw [M.full_energy]
      have h (i : V) :
          ∑ g, M.siteReturn (shiftSite i (shiftSite g x)) =
          ∑ g, M.siteReturn (shiftSite g x) :=
        Fintype.sum_equiv (Equiv.addRight i) _ _ fun g => by rw [shift_shift];rfl
      simp only [h,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun _ _ => M.pay_le D _

theorem cover_payoff (D : Finset V) (p : Dist (V → S)) :
    D.card * M.payoff univ p ≤ ∑ g, M.payoff D (shiftLaw g p) := by
  simp only [payoff,sum_add_distrib,mul_add]
  apply add_le_add (shift_shearer p D)
  simp only [shiftLaw,Dist.pushed]
  rw [← p.sum,← p.scale]
  exact p.le fun x _ => M.cover_energy D x

end Model

end Wall
end HH
