module

public import Holstein.SheetSym

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
    {A : Finset (Sites d L)} {x : Config d N L} {φ : Sites d L → Bool}


theorem partial_symmetry (p : Panel d N L a S v) (h : keep ρ₀ x)
    (g : Web.ConstantOn (grid p.hi L).stars (troubled (wind ρ₀ a) x ∪ A) φ)
    (C : Finset (Sites d L)) (q : C ⊆ A) :
    localF S v (repaint (Macro.turn a 1) φ x) C = localF S v x C := by
  let U := C.filter (fun i => φ i = true)
  let T := C.filter (fun i => ¬φ i = true)
  have cf (i) (y : i ∈ C) (j) (k : j ∈ (grid p.hi L).stars i) : φ i = φ j :=
    g i (mem_union_right _ (q y)) _ ((grid p.hi L).center i) _ k
  have r : (grid p.hi L).apart U T := by
    refine disjoint_left.mpr fun j l h' => ?_
    obtain ⟨i,u,k⟩ := (grid p.hi L).halo_mem.mp l
    obtain ⟨y,m⟩ := mem_filter.mp u
    exact (mem_filter.mp h').2 ((cf _ y _ k).symm.trans m)
  have y : localF S v (repaint (Macro.turn a 1) φ x) T = localF S v x T := by
    refine p.support _ _ _ fun j h' => ?_
    obtain ⟨i,u,k⟩ := (grid p.hi L).halo_mem.mp h'
    obtain ⟨m,n⟩ := mem_filter.mp u
    exact ite_eq_right fun e => n ((cf _ m _ k).trans e)
  have same : localF S v (repaint (Macro.turn a 1) φ x) U = localF S v (mirror (Macro.turn a 1) N ∘ x) U := by
    refine p.support _ _ _ fun j h' => ?_
    obtain ⟨i,u,k⟩ := (grid p.hi L).halo_mem.mp h'
    obtain ⟨m,n⟩ := mem_filter.mp u
    exact ite_eq_left ((cf _ m _ k).symm.trans n)

  have t := mirror_factor p x h
  have j : U ∪ T = C := filter_union_filter_not_eq ..
  rw [← j,(p.light _).factor _ _ r,(p.light x).factor _ _ r,same,t,y]

end Sheet
end HH
