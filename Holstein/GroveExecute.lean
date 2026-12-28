module

public import Holstein.GroveResult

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
variable {a c : Token d L} {p q : List (Token d L)} {O : Glow.Field d L → ℝ≥0∞}

theorem Stack.execute (r : Stack M p S B u k N P U) (q : Plan k M p)
    (d₀ : 1 ≤ d) (d₁ : d ≤ 3) (h : 1024 ≤ k) (u₀ : 0 ≤ u) :
    ∃ T Q V, Result M p u k P U T Q V := by
  induction p generalizing S B N P U with
  | nil => exact ⟨S,P,U,r.end_result h⟩
  | cons a p ih =>
    obtain ⟨C,j⟩ := r.align h q
    obtain ⟨A,l,c,w⟩ := j.choose q d₀
    obtain ⟨T,Q,V,f⟩ := ih (j.pop q d₀ d₁ h u₀ c w) q.tail
    refine ⟨T,Q,V,f.safe,f.stable,f.elastic,f.even,?_,?_⟩
    · intro F
      have t := f.bound F
      simp only [taxes,List.map_cons,List.sum_cons] at t ⊢
      rw [← add_assoc]
      exact t.trans (add_le_add_left (add_le_add_right (charge_le u c.inside F) _) _)
    intro O s y b X H J v
    have e := q.head.2.away.mono_right c.inside
    have d' (z : Token _ _) (g : z ∈ p) : z.wet ∈ spanOn Aᶜ :=
      to_off (e.mono_left (regions_sub (in_regions.mpr (Or.inr ⟨z,g,rfl⟩)))) (q.tail.member z g).1.shift
    have v' := to_off (e.mono_left (regions_sub (in_regions.mpr (Or.inl rfl)))) v
    rw [f.eq O s y (fun a g => b a (List.mem_cons_of_mem _ g)) _ _ _ v]
    exact stream_step c.patch j.law.stable (joint_le _) j.law.elastic j.law.nn s
      (b a List.mem_cons_self l c.poles_in) y d' H v' X

end Grove
end HH
