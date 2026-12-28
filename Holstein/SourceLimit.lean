module

public import Holstein.Anchored

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {x y : Site X} {s r u v : Bool} {σ τ : Spins X}

variable {w : Edge X → ℝ} {h D b a β : ℝ} {l : List (Visit X)}

theorem source_limit [Nonempty X] (hw : Budget w D) (h : ℝ) (B : Op (Infinity X))
    (g : ∀ k, Bnd (sectionOp B k) 1) (s : ∀ z ∈ l, Visit.valid z)
    (hb : 0 < b) (ha : 0 ≤ a) (hβ : 0 < β) :
    Tendsto (fun t => result w t h (header B b a :: visits l) / (partition w t (t^2*h) (β/t^2):ℂ))
      (𝓝[>] 0) (𝓝 ((observable w h (source B) b l : ℂ) /
        (Z (Flow.spin w h) (frame (Flow.spin w h)) β:ℂ))) := by
  have m : ∀ y ∈ header B b a :: visits l, Sound y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|r
    · exact header_sound B hb ha g
    · exact scheduled s y r
  have q : Tendsto (leading w h (header B b a :: visits l)) atTop
      (𝓝 ((observable w h (source B) b l : ℝ) : ℂ)) := by
    have d := (weights_limit l).mul_const
      (trace (kernel (Flow.spin w h) b * source B * (l.map (insertSpin w h)).prod))
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp d).congr
      (fun k => (add_source w h B b a l k).symm)
  have p := tendsto_nhds_unique (first_limit hw h m (by simp)).1 q
  rw [← p]
  exact normalized_limit hw h hβ m (by simp)

theorem amp_bound (s r : Bool) {u : ℝ} (p : 0 < u) :
    0 < exactAmp s r u ∧ exactAmp s r u ≤ exp (-u/2) := by
  refine ⟨exp_pos _,exp_le_exp.mpr ?_⟩
  have a : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  split <;> linarith [exp_pos (-u)]

omit [Fintype X] [DecidableEq X] in
theorem weights_bound (s : ∀ z ∈ l, Visit.valid z) : 0 < weights l ∧ weights l ≤ 1 := by
  induction l with
  | nil => simp [weights]
  | cons z l ih =>
    obtain ⟨a,b⟩ := ih (fun y hy => s _ (List.mem_cons_of_mem _ hy))
    have c := (s z (by simp)).2.2
    obtain ⟨p,q⟩ := amp_bound z.s z.r c
    rw [weights,List.map_cons,List.prod_cons]
    exact ⟨mul_pos p a,(mul_le_of_le_one_left a.le (q.trans (exp_le_one_iff.mpr (by linarith)))).trans b⟩

theorem spinUnit_bound (z : Visit X) :
    Bnd (spinUnit z.x z.y z.s z.r z.u z.v) 1 := by
  unfold spinUnit
  split
  · exact (unitM_bound _ _).loc' _
  · refine ⟨zero_le_one,fun v => ?_⟩
    simpa only [Matrix.zero_mulVec,len,mass,Pi.zero_apply,zero_pow (by norm_num : 2≠0),
      sum_const_zero,sqrt_zero,one_mul] using len_nonneg v

end EndTrace
end HH
