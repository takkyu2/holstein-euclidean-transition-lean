module

public import Holstein.SheetOdd

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}

/-- Hypotheses shared by the central and the exterior charts at a given cutoff. -/
structure Seed (d N L : ℕ) (S : Trial ρ₀) (v : ℝ) : Prop where
  lo : 2 ≤ d
  hi : d ≤ 3
  sizeL : 3 ≤ L
  period : 600 ≤ L
  sizeN : 2*(S.m+1) < N
  hop : 0 < S.t
  cold : 1000000 ≤ S.D.c
  sharp : ∃ ε, Precise S ε
  zone : v ∈ Wall.Model.zone (32*S.D.c)

omit [NeZero L] in
theorem seed (p : Sheet.Panel d N L a S v) : Seed d N L S v :=
  ⟨p.lo,p.hi,p.sizeL,p.period,p.sizeN,p.hop,p.cold,p.sharp,p.in_zone⟩

abbrev Picks (S : Trial ρ₀) (X : Type) := X → Pick S.m

def view (S : Trial ρ₀) (v : ℝ) (b : Pick S.m) (i : Tri.Spin N) : Sew.Tag :=
  {styleU S.D v i with pick := encode b}

variable {X E : Type} [DecidableEq X] [DecidableEq E] (g : E → X × X)
    (S : Trial ρ₀) (v : ℝ) (w : Picks S X) (x : X → Tri.Spin N)

def observe (S : Trial ρ₀) (v : ℝ) (w : Picks S X) (x : X → Tri.Spin N) (j : X) :=
  view S v (w j) (x j)

omit [DecidableEq X] [DecidableEq E] in
theorem toll (i : E) : basic g S.D (observe S v w x) i =
    roadW S.D (x (g i).1) (x (g i).2) :=
  Shard.toll g S x v i

theorem real_raw (A : Finset X) (Y : Finset E) :
    conj (raw g A Y S (observe S v w x)) = raw g A Y S (observe S v w x) :=
  Marks.real S _ _ (u:=v/slope S.D) fun _ => by simp [tags,observe,view,styleU,style]

variable [Fintype E]

def value (A : Finset X) := (weight g A S (observe S v w x)).re

theorem real_eq (A : Finset X) :
    (value g S v w x A : ℂ) = weight g A S (observe S v w x) := by
  apply Complex.conj_eq_iff_re.mp
  simp only [Shard.weight,Shard.total,map_mul,real_raw,map_prod]
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  unfold tax
  split
  · exact Complex.conj_ofReal _
  rw [map_inv₀,dyad,real_raw]

theorem parts (A B : Finset X) (h : Disjoint (touch g A) (touch g B)) :
    value g S v w x (A ∪ B) = value g S v w x A * value g S v w x B := by
  rw [← Complex.ofReal_inj,Complex.ofReal_mul,real_eq,real_eq,real_eq]
  exact components _ _ _ _ h

end Lens
end HH
