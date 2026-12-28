module

public import Holstein.CutPeriod

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {B E : Finset (V × V)} {i j : V} {e e' : V × V}
open scoped Classical

def bad (z : V → ℝ) := M.links.filter fun e => z e.1 ≠ z (dst e)
def partOf (z : V → ℝ) (k : V × V) := M.clump (M.bad z) k
def differential (z : V → ℝ) (k : V × V) (i t : V) :=
  if (i,t) ∈ M.partOf z k then z (i+t)-z i else 0

variable {z : V → ℝ} {k : V × V}

theorem on_part (c : e ∈ M.partOf z k) : e ∈ M.links ∧ z e.1 ≠ z (dst e) :=
  mem_filter.mp (mem_filter.mp c).1

theorem beside (c : marked (M.partOf z k) j) (t : V) (ht : t ∈ M.dirs)
    {u : V} (l : touches (i,t) u) (p : j = u ∨ M.adjacent j u) :
    M.differential z k i t = z (i+t)-z i := by
  rw [differential]
  split
  · rfl
  · next g =>
      obtain ⟨a,b,w⟩ := c
      by_contra d
      have v : (i,t) ∈ M.bad z := mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_univ _, ht⟩,fun f => d (sub_eq_zero.mpr f.symm).symm⟩
      exact g (M.clump_closed _ _ b v ⟨_,_,w,l,p⟩)

omit [DecidableEq V] in
theorem forward (i : V) {t : V} (l : t ∈ M.dirs) : M.adjacent i (i+t) :=
  ⟨(i,t),mem_product.mpr ⟨mem_univ _,l⟩,.inl rfl,.inr rfl⟩
omit [DecidableEq V] in
theorem backward (i : V) {t : V} (l : t ∈ M.dirs) : M.adjacent (i+t) i :=
  ⟨(i,t),mem_product.mpr ⟨mem_univ _,l⟩,.inr rfl,.inl rfl⟩

theorem closed_part (z : V → ℝ) (k : V × V) : M.Closed (M.differential z k) := by
  intro i t ht s hs
  have e : i+t+s = i+s+t := add_right_comm ..
  by_cases p : marked (M.partOf z k) i
  · rw [M.beside (i:=i) p t ht (.inl rfl) (.inl rfl),
      M.beside (i:=i) p s hs (.inl rfl) (.inl rfl),
      M.beside (i:=i+t) p s hs (.inl rfl) (.inr (M.forward i ht)),
      M.beside (i:=i+s) p t ht (.inl rfl) (.inr (M.forward i hs)),e]
    ring
  by_cases q : marked (M.partOf z k) (i+t+s)
  · have r : marked (M.partOf z k) (i+s+t) := e ▸ q
    rw [M.beside (i:=i+t) q s hs (.inr rfl) (.inl rfl),
      M.beside (i:=i+s) r t ht (.inr rfl) (.inl rfl),
      M.beside (i:=i) q t ht (.inr rfl) (.inr (M.backward (i+t) hs)),
      M.beside (i:=i) r s hs (.inr rfl) (.inr (M.backward (i+s) ht)),e]
    ring
  have u (r) : (i,r) ∉ M.partOf z k := fun a => p ⟨_,a,.inl rfl⟩
  have v : (i+t,s) ∉ M.partOf z k := fun a => q ⟨_,a,.inr rfl⟩
  have w : (i+s,t) ∉ M.partOf z k := fun a => q ⟨_,a,.inr e.symm⟩
  simp only [differential,ite_eq_right (u _),ite_eq_right v,ite_eq_right w]

end Model

end Wall
end HH
