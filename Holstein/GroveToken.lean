module

public import Holstein.GroveMargin

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Grove

open scoped ENNReal
open Period Z8 Wave Glow Globe
variable {d L r R N : ℕ} {x y z : Sites d L} {i j : Fin d}
    {A B C D : Finset (Roads d L)} {S T : Finset (Finset (Roads d L))}
    {U V : Glow.Field d L → ℝ} {F G H : Glow.Field d L}
    {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
    {l o : List (Sites d L)} {k m δ s t : ℝ}
variable [NeZero L] {M M' : Finset (Sites d L)}
variable {u v w : ℝ} {C₀ : Finset (Roads d L)}

structure Token (d L : ℕ) where
  n : ℕ
  z : Sites d L
  core : Finset (Sites d L)
  move : Glow.Field d L
  wet : Glow.Field d L

variable {a c : Token d L}

def foot (M : Finset (Sites d L)) : Finset (Roads d L) := M ×ˢ univ

def Token.zone (a : Token d L) := box a.z (outer a.n)
def Token.far (a : Token d L) (M : Finset (Sites d L)) :=
  ∀ x ∈ M, 4*outer a.n < sep a.z x

structure Token.Good (k : ℝ) (a : Token d L) : Prop where
  positive : 0 < a.n
  small : 2*outer a.n+1 < L
  center : a.z ∈ a.core
  domain : ∀ x ∈ a.core, sep x a.z ≤ innerR a.n
  held : a.move ∈ spanOn (box a.z (innerR a.n))
  spins : ∀ x ∉ a.core, ∀ i j, curl a.move x i j = 0
  shift : a.wet ∈ spanOn (foot a.core)
  norm : k*(‖a.move‖+‖a.wet‖) ≤ unit a.n

theorem Token.Good.inside (h : a.Good k) :
    foot a.core ⊆ box a.z (innerR a.n) :=
  fun _ e => mem_filter.mpr ⟨mem_univ _,h.domain _ (mem_product.mp e).1⟩

omit [NeZero L] in
theorem Token.far.sub (h : a.far M) (e : M' ⊆ M) : a.far M' :=
  fun _ p => h _ (e p)

theorem Token.far.away (h : a.far M) : Disjoint (foot M) a.zone := by
  rw [disjoint_left]
  intro e b g
  have p := h e.1 (mem_product.mp b).1
  rw [Loop.reverse] at p
  have := (mem_filter.mp g).2
  omega

end Grove
end HH
