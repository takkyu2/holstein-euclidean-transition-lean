module

public import Holstein.Specification

@[expose] public section
noncomputable section

open Filter Topology Real
namespace HH
namespace Z8

open Finset

/-- Fin carries cyclic addition. The Bool site coordinate is the A/B label. -/
abbrev Box (d L : ℕ) := Fin d → Fin L
abbrev Index (d m L : ℕ) := Box d L × Fin m
abbrev Slot (d m : ℕ) := Fin m ⊕ (Fin d × Bool)

def delta {d L : ℕ} [NeZero L] (i : Fin d) (b : Bool) : Box d L :=
  Pi.single i (if b then 1 else -1)

def offset {d m L : ℕ} [NeZero m] [NeZero L] : Slot d m → Index d m L
  | .inl j => (0,j)
  | .inr (i,b) => (delta i b,0)

def neigh {d m L : ℕ} [NeZero m] [NeZero L] (x : Index d m L) :=
  univ.image fun a : Slot d m => x + offset a

def wire (d m L : ℕ) [NeZero m] [NeZero L] (e : Edge (Index d m L)) : ℝ :=
  if e.2 ∈ neigh e.1 then 1 else 0

def Link {d m L : ℕ} [NeZero m] [NeZero L] (x y : Site (Index d m L)) :=
  x.1 ≠ y.1 ∧ 0 < wire d m L (x.2,y.2)

def Crystal (d m L : ℕ) [NeZero m] [NeZero L] : Prop :=
  let w := wire d m L
  Fintype.card (Site (Index d m L)) = 2*m*L^d ∧
  (∀ e, w e = 0 ∨ w e = 1) ∧ (∀ i j, w (i,j) = w (j,i)) ∧
  (∀ i, #{j | 0 < w (i,j)} = m + 2*d) ∧ Budget w (m + 2*(d:ℝ)) ∧
  (∀ x y : Site (Index d m L), Relation.ReflTransGen Link x y) ∧
  ∀ x y : Site (Index d m L), ∃ f : Equiv.Perm (Site (Index d m L)),
    f x = y ∧ ∀ u v, Link (f u) (f v) ↔ Link u v

def scale (m : ℕ) (t : ℝ) := m * (J*t^2)
def beta (c : ℝ) (m : ℕ) (t : ℝ) := c / scale m t
def field (m : ℕ) (t h : ℝ) := scale m t * h

/-- n indexes every torus length L ≥ 3. -/
def press (d m : ℕ) [NeZero m] (t β μ : ℝ) (n : ℕ) :=
  Heat.free (wire d m (n+3)) t β μ

end Z8
end HH
