module

public import Holstein.BloomHit
public import Holstein.BloomLoss

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Gas.Net

open Wall
variable {V : Type} [DecidableEq V] (G : Net V)
    {A B C D : Finset V} {i j : V} {w u t : Finset V → ℝ} {p r : ℝ}
open scoped Classical
variable [Fintype V]
variable {G} (h : G.Seed p w)
include h

theorem Seed.tail_cost (z : C ∈ G.clan i A) (B : Finset V) :
    (∑ D ∈ (A \ G.halo C).powerset, G.hit p w A B (C ∪ D)) ≤
      (256*p)^C.card * G.tail p w A (B \ C) := by
  have t := h.pos
  have x : (A \ G.halo C).powerset ⊆ A.powerset := powerset_mono.mpr sdiff_subset
  rw [tail,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg x
    (fun D _ _ => mul_nonneg (by positivity) (h.hit_pos A (B \ C) D)))
  refine sum_le_sum fun D f => ?_
  by_cases g : B ⊆ C ∪ D
  · have y : B \ C ⊆ D := fun j b =>
      (mem_union.mp (g (mem_sdiff.mp b).1)).resolve_left (mem_sdiff.mp b).2
    obtain ⟨u,v,-⟩ := G.mem_clan.mp z
    rw [hit,ite_eq_left g,hit,ite_eq_left y]
    exact h.loss _ ⟨_,u⟩ v (G.avoid.mp (mem_powerset.mp f)).2
  rw [hit,ite_eq_right g]
  exact mul_nonneg (by positivity) (h.hit_pos _ _ _)

omit h in
theorem clan_mass (G : Net V) (i : V) (A : Finset V) : (∑ C ∈ G.clan i A, decay^C.card) ≤ 1 := by
  have d := decay_pos
  refine le_trans ?_ ((G.mass_limit i).trans (by norm_num))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun C => C ⊆ A) (G.family i))
    (fun C _ _ => by positivity))
  refine sum_le_sum fun C t => le_mul_of_one_le_left (by positivity) ?_
  exact_mod_cast (show 1 ≤ C.card from card_pos.mpr ⟨i,(G.mem_clan.mp t).1⟩)

end Gas.Net
end HH
