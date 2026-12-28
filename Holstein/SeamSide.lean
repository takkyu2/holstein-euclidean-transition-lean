module

public import Holstein.ShardBoss
public import Holstein.SeamPick
public import Holstein.SeamClear
public import Holstein.SeamPotential

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

open Period

variable {d L : ℕ} [NeZero L] (v : d ≤ 3) (e : 600 ≤ L)
    {s : Fin 6} {b : Bool} {R : Finset (Sites d L)} (p : Seam.Pick v s b R)

def side (s : Fin 6) (b : Bool) (R : Finset (Sites d L)) (x : Sites d L) :=
  decide (Seam.shade s x = b ∧ x ∉ R)

def lead (v : d ≤ 3) (s : Fin 6) (R : Finset (Sites d L)) (x : Sites d L) :=
  if x ∈ (grid v L).halo R then boss (grid v L) R x else Seam.rep s x

theorem internal (s : Fin 6) (b : Bool) (R : Finset (Sites d L)) (i : Roads d L)
    (t : side s b R (streets d L i).1 = side s b R (streets d L i).2) :
    i ∈ touch (streets d L) R ∨
      Seam.shade s (streets d L i).1 = Seam.shade s (streets d L i).2 := by
  by_cases j : i ∈ touch (streets d L) R
  · exact Or.inl j
  rw [mem_touch,not_or] at j
  have y := j.1
  have z := j.2
  simp only [side,decide_eq_decide,y,z,not_false_eq_true,and_true] at t
  right
  cases a : Seam.shade s (streets d L i).1 <;>
    cases g : Seam.shade s (streets d L i).2 <;> cases b <;> simp_all

include e p in
theorem inside (i : Roads d L) (r : (streets d L i).1 ∈ R ∨ (streets d L i).2 ∈ R) :
    side s b R (streets d L i).1 = side s b R (streets d L i).2 := by
  have n : Seam.shade s (streets d L i).1 ≠ Seam.shade s (streets d L i).2 := by
    intro w
    have k := Seam.endpoints (x:=i.1) (i:=i.2) e w
    rcases r with u|u
    · exact Seam.far (p.clear _ u) k.1
    exact Seam.far (p.clear _ u) k.2
  rcases r with u|u
  · have j := p.color _ u
    simp [side,u,← j,Ne.symm n]
  have j := p.color _ u
  simp [side,u,← j,n]

include e p in
theorem disjoint_cut (i : Roads d L)
    (q : Seam.shade s (streets d L i).1 = Seam.shade s (streets d L i).2) :
    (streets d L i).1 ∉ (grid v L).halo R ∧ (streets d L i).2 ∉ (grid v L).halo R := by
  have g (x : Sites d L) (k : Seam.near s x) (j : x ∈ (grid v L).halo R) : False := by
    obtain ⟨y,t,h⟩ := (grid v L).halo_mem.mp j
    exact Seam.away v e (p.clear _ t) h k
  have z := Seam.endpoints (x:=i.1) (i:=i.2) e q
  exact ⟨g _ z.1,g _ z.2⟩

include e p in
theorem lead_bond (i : Roads d L)
    (w : side s b R (streets d L i).1 = side s b R (streets d L i).2) :
    lead v s R (streets d L i).1 = lead v s R (streets d L i).2 := by
  rcases internal _ _ _ i w with t|q
  · obtain ⟨y,z⟩ := both_near v t
    rw [lead,lead,ite_eq_left y,ite_eq_left z]
    exact same_boss _ _ p.spaced (adjacent v i) ((mem_touch ..).mp t)
  obtain ⟨y,z⟩ := disjoint_cut v e p i q
  rw [lead,lead,ite_eq_right y,ite_eq_right z]
  exact Seam.rep_edge (x:=i.1) (i:=i.2) v e q

end Shard
end HH
