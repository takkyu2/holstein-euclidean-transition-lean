module

public import Holstein.DirectSites

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard
open Macro Tri Wall Wall.Model
variable {d m : ℕ} [NeZero m] {c t k u v q z : ℝ} {D : Junction}

theorem exclusive (a : 2 ≤ d) (l : Checkerboard d m c t k) (r : Coherent d m c t k) :
    False := by
  let i : Fin d := ⟨0,by omega⟩
  have f := l.2.1.2.2 i
  have w := r.2.1
  exact w.1.not_ge (ge_of_tendsto f (w.2.2.mono fun _ h => h i))

theorem separating {h : ℝ} {P Q : ℝ → Prop} (z : h ∈ Set.Icc 0 (Δ-1/32))
    (l : ∀ k ∈ Set.Ico 0 h, P k) (r : ∀ k ∈ Set.Ioc h (Δ-1/32), Q k)
    (w : ∀ k, P k → Q k → False) : Separating P Q h := by
  refine ⟨fun k q => w k q.1 q.2,?_⟩
  intro j b
  constructor
  · rintro ⟨w₀,f⟩
    rcases lt_trichotomy j h with v|v|v
    · obtain ⟨x,p,q⟩ := exists_between v
      exact (w x (l x ⟨b.1.trans p.le,q⟩) (f x ⟨p,q.le.trans z.2⟩)).elim
    · exact v
    obtain ⟨x,p,q⟩ := exists_between v
    exact (w x (w₀ x ⟨z.1.trans p.le,q⟩) (r x ⟨p,q.le.trans b.2⟩)).elim
  rintro rfl
  exact ⟨l,r⟩

/-- A common phase boundary can also be determined by the static susceptibility alone. -/
theorem unique_boundary {h : ℝ} (a : 2 ≤ d) (b : d ≤ 3) (z : h ∈ Set.Icc 0 (Δ-1/32))
    (l : ∀ k ∈ Set.Ico 0 h, Checkerboard d m c t k)
    (r : ∀ k ∈ Set.Ioc h (Δ-1/32), Coherent d m c t k) :
    UniqueBoundary d m c t h := by
  refine ⟨separating z l r (fun _ => exclusive a),separating z ?_ ?_ ?_⟩
  · intro k g
    exact ⟨beta c m t * (pairCap d m + 2),(l k g).2.2.2.2.2.mono fun _ w => w.2.1⟩
  · intro k g
    obtain he|he : d = 2 ∨ d = 3 := by omega
    · subst d
      exact ((r k g).2.2.2.2.2 rfl).2.2.1.2.1
    subst d
    exact ((r k g).2.2.2.2.1 rfl).2.2.2.1.2.1
  intro k w p
  obtain ⟨B,s⟩ := w
  obtain ⟨_,g,t⟩ := (s.and (p.eventually (eventually_gt_atTop B))).exists
  exact t.not_ge g

end Z8
end HH
