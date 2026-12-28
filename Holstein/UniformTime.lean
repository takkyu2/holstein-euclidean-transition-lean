module

public import Holstein.GroupTime

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro


open EndTrace
variable {X : Type} [Fintype X] [DecidableEq X]


def timeAvg (c h : ℝ) (q : Schedule (Spins X)) :=
  let H := completeCell X (size X * J * h)
  trace (evolve H (spinBeta X c) q) / Macro.part H (spinBeta X c)

theorem timeBound [Nonempty X] {c h M : ℝ} (hc : 0 < c) (v : |h| ≤ Δ) (b : 0 ≤ M)
    {q : Schedule (Spins X)} (s : UnitTimes X q)
    (u : 4 * exp (1+M) * (spinBeta X c * 32) ≤ 1) :
    |timeAvg c h q - reading X c h (static q)| ≤ shiftError M q.length := by
  let H := completeCell X (size X * J * h)
  have a : Hᵀ = H := spin_sym ..
  have k := move_all a (complete a) b
    (show 0 ≤ spinBeta X c from div_nonneg hc.le (mul_pos (size_pos X) J_pos).le)
    (clean_times v s) s.1 u
  simp only [timeAvg,reading,← sub_div,abs_div,abs_of_pos (part_pos ..)]
  exact (div_le_iff₀ (part_pos ..)).mpr k

theorem beta_small (c : ℝ) : Tendsto (fun m => spinBeta (Fin m) c) atTop (𝓝 0) :=
  (size_limit.atTop_mul_const J_pos).const_div_atTop _

theorem uniform_time {c : ℝ} (hc : 0 < c) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ℝ, |h| ≤ Δ →
      ∀ q : Schedule (Spins (Fin m)), UnitTimes (Fin m) q → q.length = k →
      |timeAvg c h q - reading (Fin m) c h (static q)| < ε := by
  obtain ⟨M,b,g⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((error_zero k).eventually (gt_mem_nhds he))).exists
  have t := ((beta_small c).mul_const 32).const_mul (4 * exp (1+M))
  rw [zero_mul,mul_zero] at t
  filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds zero_lt_one)] with
    m hn u h v q s f
  let : NeZero m := ⟨hn.ne'⟩
  exact (timeBound hc v b s (le_of_lt u)).trans_lt (by rw [f];exact g)

theorem slot_regroup {I : Type} [DecidableEq I] [Fintype I] (A : Op I) (β : ℝ)
    (q : Schedule I) : evolve A β q =
      realWord A (q.map fun x => (β*x.1,x.2)) := by
  simp [evolve,realWord,Function.comp_def]

theorem spin_word {c : ℝ} (hc : 0 < c) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ℝ, |h| ≤ Δ →
      ∀ q : Schedule (Spins (Fin m)), q.length = k → (q.map Prod.fst).sum = spinBeta (Fin m) c →
      (∀ x ∈ q, 0 ≤ x.1 ∧ Atom (Fin m) x.2) →
      let H := completeCell (Fin m) (size (Fin m) * J * h)
      |trace (realWord H q) / Macro.part H (spinBeta (Fin m) c) -
        reading (Fin m) c h (static q)| < ε := by
  filter_upwards [eventually_gt_atTop 0,uniform_time hc k he] with m hn t h v q f a z
  let : NeZero m := ⟨hn.ne'⟩
  let b := spinBeta (Fin m) c
  have p : 0 < b := div_pos hc (mul_pos (size_pos _) J_pos)
  let r := q.map (fun x => (x.1/b,x.2))
  have l : (r.map Prod.fst).sum = 1 := by
    have e : r.map Prod.fst = (q.map Prod.fst).map (fun x => x/b) := by
      simp [r,Function.comp_def]
    rw [e]
    have d (s : List ℝ) : (s.map fun i => i/b).sum = s.sum/b := by
      induction s with
      | nil => simp
      | cons x l ih => simp [ih,add_div]
    rw [d,a];exact div_self p.ne'
  have u : UnitTimes (Fin m) r := by
    refine ⟨l,fun x hx => ?_⟩
    obtain ⟨y,w,rfl⟩ := List.mem_map.mp hx
    exact ⟨div_nonneg (z _ w).1 p.le,(z _ w).2⟩
  have j := t h v r u (by simp [r,f])
  have o : r.map (fun x => (b*x.1,x.2)) = q := by
    simp [r,Function.comp_def,mul_div_cancel₀ _ p.ne']
  have w : static r = static q := by simp [static,r,Function.comp_def]
  simp only [timeAvg,slot_regroup,w] at j
  unfold b at o
  rw [o] at j
  exact j

end Transport
end HH
