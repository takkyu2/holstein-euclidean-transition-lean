module

public import Holstein.BestPressure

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

def quarter (K : ℝ) (a : Phase.Color) := if a = .sc then K else 0
def tax (K R δ η : ℝ) (a : Phase.Color) := quarter K a + 2*R*δ + 2*η

def miss (a : Phase.Color) (s : S) : ℝ := if M.col s ≠ a then 1 else 0

def collar (η : ℝ) := ∀ (D : Finset V) (x y : V → S),
    Same D x y → M.bodies D x ≤ M.bodies D y + η * M.area D

/-- Compare two whole-domain orientations separated by half a period. -/
structure Control (K R η : ℝ) (r : Equiv.Perm S) : Prop where
  edge : M.collar η
  nn : 0 ≤ R
  square : Function.Involutive r
  color : ∀ s, M.col (r s) = M.col s
  charge : ∀ x, M.site (r ∘ x) = M.site x
  rel : ∀ s t, M.cost (r s) (r t) = M.cost s t
  mean : ∀ a s t, M.cost s t + M.cost (r s) t ≤
    2 * (quarter K a + R * (M.miss a s + M.miss a t))

def turnLaw (r : Equiv.Perm S) (p : Dist (V → S)) := p.push fun x => r ∘ x

omit [AddCommGroup V] in
theorem avg_miss (i : V) (a : Phase.Color) :
    p.avg (fun x => M.miss a (x i)) = p.prob (fun x => M.col (x i) ≠ a) := by
  simp only [miss,Dist.prob]
  apply p.eq
  intro x _
  split_ifs <;> rfl

omit [AddCommGroup V] in
theorem turn_entropy (r : Equiv.Perm S) (D : Finset V) (p : Dist (V → S)) :
    info (turnLaw r p) D = info p D := by
  rw [info,turnLaw,Dist.pushed,info]
  refine p.eq fun x _ => ?_
  rw [cyl,cyl,Dist.push_prob]
  simp only [Same,Function.comp_apply,r.injective.eq_iff]
  rfl

variable {r : Equiv.Perm S}

omit [Fintype S] in
theorem turn_energy (h : M.Control K R η r) (D : Finset V) (x : V → S) :
    M.energy D (r ∘ x) = M.energy D x := by
  have g (i : V) : shiftSite i (r ∘ x) = r ∘ shiftSite i x := rfl
  simp only [energy,bodies,g,h.charge,expense,Function.comp_apply,h.rel]

theorem turn_payoff (h : M.Control K R η r) (D : Finset V) (p : Dist (V → S)) :
    M.payoff D (turnLaw r p) = M.payoff D p := by
  rw [payoff,turn_entropy,payoff,turnLaw,Dist.pushed]
  simp only [M.turn_energy h]

theorem turn_concentrated (h : M.Control K R η r) (g : M.Concentrated D a δ p) :
    M.Concentrated D a δ (turnLaw r p) := by
  intro i hi
  rw [turnLaw,Dist.push_prob]
  simp only [Function.comp_apply,h.color]
  exact g i hi

end Model

end Wall
end HH
