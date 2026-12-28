module

public import Holstein.TrunkProbe

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}
variable {a c : Token d L} {l : List (Token d L)}
variable {H J v : Glow.Field d L} {s t : ℝ}
variable {U V : Glow.Field d L → ℝ} {δ : ℝ}

theorem Scheme.detached (s : Scheme b k q G X l Y)
    (h : Bill b (load q) (l.map Token.core) Y x A) : Plan k A (Trunk.detach l A) := by
  rcases (s.invoice h).2.2.2.2 with ⟨rfl,_,j⟩|rfl
  · simpa using s.detach j
  exact ⟨s.plan.order.filter _,fun _ y => s.plan.member _ (detach_mem.mp y).1⟩

theorem support_curl (p : Loop.encodes H (Loop.trim q A)) :
    ∀ x ∉ A, ∀ i j, Glow.curl H x i j = 0 := by
  intro x t i j
  rw [p]
  simp [Loop.trim,t,Arc.step]

theorem Scheme.remove (s : Scheme b k q G X l Y)
    (w : Bill b (load q) (l.map Token.core) Y x A)
    (h : 3 ≤ L) (d₀ : 2 ≤ d) (j : d ≤ 3) (c : 10000*rate b ≤ k)
    (p : Probe k v) (r : Seed (regions A (Trunk.detach l A)) δ k V) (y : δ ≤ unit b)
    (m : Loop.encodes H (Loop.trim q A)) (e : Wave.cut (Glow.flat univ) H = H)
    (g : J ∈ Globe.spanOn (foot A)) (f : ∀ z, Wave.flaw k V (z-J) - Wave.flaw k U z ≤ rate b*n)
    (a : A.card ≤ Loop.bulk (Loop.trim q A)+n) (u : ‖J‖^2 ≤ 48*n) :
    stream k U 1 v (Trunk.detach l A) H J ≤
      ENNReal.ofReal (exp (2+4201*rate b*n-due b q x A H)) *
        stream k V 1 0 (Trunk.detach l A) 0 0 := by
  have o := s.detached w
  have t := p.bound o j r.pos (fun a i =>
    y.trans (unit_ge (s.parts a (detach_mem.mp i).1).level))
  obtain ⟨_,_,i,z,_⟩ := s.invoice w
  have k₀ : 1024 ≤ k := by linarith only [c,rate_min b]
  refine (o.erase r (by omega) j k₀ g (support_curl m) f (Submodule.zero_mem _) v).trans ?_
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)) bot_le
  rw [Wave.base,norm_zero]
  linarith only [t,payable j h i z m c p.1 e a u]

end Trunk
end HH
