module

public import Holstein.BoughMount

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard Period
variable {ρ₀ : Option Bool} {d L : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L) (e : 600 ≤ L)
    (S : Trial ρ₀) (a : 2 ≤ d) (t : 0 < S.t)
    (z : Period.Sites d L → Sew.Tag) {ε : ℝ} (u : Accurate S ε)
    (m : Within (radius S.D) z) (l : ∀ i, (z i).angle = 0)
variable {R A C : Finset (Period.Sites d L)} {r : ℝ} {b : Bool} {σ : Fin 6}
    (p : Seam.Pick v σ b R) (x : Period.Roads d L → ℝ)

include p h in
theorem independent : noBoth (streets d L) R := by
  intro i y w
  exact disjoint_left.mp (p.spaced _ y _ w ((street_neat d h).apart i))
    (Shard.adjacent v i) ((grid v L).center _)

include e p h in
theorem vertical :
    ∃ q : Sites d L → ℝ, ∀ i,
      Shard.side σ b R (streets d L i).1 = Shard.side σ b R (streets d L i).2 →
      q (streets d L i).1 - q (streets d L i).2 = x i := by
  let q := fun y => if y ∈ (grid v L).halo R then
    offset (streets d L) x y (boss (grid v L) R y) else Seam.potential x σ y
  refine ⟨q,fun i w => ?_⟩
  rcases internal _ _ _ i w with t|k
  · obtain ⟨y,z⟩ := both_near v t
    simp only [q,ite_eq_left y,ite_eq_left z]
    exact star (street_neat d h) p.spaced (Shard.adjacent v i) ((mem_touch ..).mp t) x
  obtain ⟨y,z⟩ := disjoint_cut v e p i k
  simp only [q,ite_eq_right y,ite_eq_right z]
  exact Seam.gradient (x:=i.1) (i:=i.2) x v e k

end Bough
end HH
