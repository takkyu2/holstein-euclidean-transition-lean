module

public import Holstein.PinWeight
public import Holstein.Sheet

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


variable {B : ℝ}

theorem full_trial (p : Dist (V → S)) :
    M.payoff univ p ≤ size V * M.pressure := by
  have v : ∃ _ : V → S, True := by
    by_contra! e
    have n : IsEmpty (V → S) := ⟨fun x => e x⟩
    simpa using p.total
  rw [pressure,mul_div_cancel₀ _ (size_pos _).ne',payoff,info]
  simp only [cyl_full]
  exact law_comparison p v (fun _ _ => trivial)

theorem true_price (h : M.Maximizer a δ p) : M.price a δ ≤ M.pressure := by
  apply le_of_mul_le_mul_left _ (size_pos V)
  rw [← M.price_formula h]
  exact M.full_trial _

theorem pinned_price (h : M.LocalBound B) (c : M.dirs.card ≤ 3) (v : M.Limited D δ)
    {u : S} (g : M.col u = a) (b : 0 ≤ δ) (l : M.Maximizer a δ p) :
    M.pressure * size V ≤ size V * M.price a δ +
      (17*B + log (size S))*(M.strip D).card := by
  let : Nonempty S := ⟨u⟩
  let y := fun _ : V => u
  let P := M.Pinned D a y
  have i : P y := ⟨fun _ _ => rfl,fun _ _ => g⟩
  have full : ∃ x, P x := ⟨_,i⟩
  let q := boltz (M.energy univ) P full
  have k : M.Concentrated univ a δ q := by
    intro j _
    by_cases e : j ∈ D
    · exact v a y full j e
    · apply le_trans _ b
      apply q.bound
      intro x f
      have u := ((supported (M.energy univ) full x).mp f).1 j (mem_compl.mpr e)
      simp [u,y,g]
  refine (M.pin_lower (A:=M.strip D) (P:=P) h c u
    (fun x r => M.preserve_pins i fun j f => r _ (mem_filter.mpr ⟨mem_univ _,f⟩))).trans ?_
  rw [← M.price_formula l,← boltz_exact _ full]
  refine add_le_add_left ?_ _
  simpa only [payoff,info,cyl_full,q] using l.2 q k

end Model

end Wall
end HH
