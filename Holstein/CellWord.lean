module

public import Holstein.LargeSource

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment

variable {X : Type} [Fintype X] [DecidableEq X]

variable {i j k : Infinity X} {D : Op (Infinity X)} {K : ℕ}
variable {w : Edge X → ℝ} {D₀ h b a β C : ℝ} {z : List (Visit X)}

theorem complete_budget (X : Type) [Fintype X] [Nonempty X] :
    Budget (fun _ : Edge X => 1) (size X) := by
  have g : 1 ≤ size X := by unfold size;exact_mod_cast Fintype.card_pos (α:=X)
  simpa [Budget,Rows,size] using g

def delays (z : List (Visit X)) := (z.map Visit.loss).sum
def delaysOdd (z : List (Visit X)) := (z.map Visit.lag).sum
def fullList (B : Op (Infinity X)) (b a : ℝ) (z : List (Visit X)) := header B b a::visits z
def OpenAt (t b a : ℝ) (z : List (Visit X)) :=
  0 < b/t^2-a ∧ ∀ r ∈ z, 0 < r.dt/t^2-r.loss ∧ 0 < r.lag

omit [Fintype X] [DecidableEq X] in
theorem open_times (s : ∀ y ∈ z, Visit.valid y) (hb : 0 < b) (a : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), OpenAt t b a z := by
  have k : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r ∈ z, 0 < r.dt/t^2-r.loss ∧ 0 < r.lag := by
    induction z with
    | nil => simp
    | cons r z ih =>
      have p := s _ (List.mem_cons_self ..)
      filter_upwards [(cold p.1).eventually (eventually_gt_atTop r.loss),
        ih (fun y hy => s _ (List.mem_cons_of_mem _ hy))] with t v u y hy
      rcases List.mem_cons.mp hy with rfl | i
      · exact ⟨sub_pos.mpr v,p.2.2⟩
      exact u _ i
  filter_upwards [(cold hb).eventually (eventually_gt_atTop a),k] with t v h
  exact ⟨sub_pos.mpr v,h⟩

theorem times_word (t : ℝ) (z : List (Visit X)) :
    lengthSum ((visits z).map (realize t)) =
      (z.map Visit.dt).sum / t^2 - delays z + delaysOdd z ∧
    Word.bill ((visits z).map (realize t)) = delaysOdd z := by
  induction z with
  | nil => simp [lengthSum,Word.bill,visits,delays,delaysOdd]
  | cons y z ih =>
    rw [show visits (y::z) = y.leave::y.arrive::visits z by simp [visits,Visit.plans]]
    simp only [lengthSum,Word.bill,List.map_cons,List.sum_cons,Visit.leave,Visit.arrive,realize,
      Gap.time,paid,Bool.false_eq_true,↓reduceIte,delays,delaysOdd] at ih ⊢
    constructor
    · rw [ih.1];ring
    rw [ih.2,zero_add]

theorem length_word (t b a : ℝ) (B : Op (Infinity X)) (z : List (Visit X))
    (d : a + delays z = delaysOdd z) :
    lengthSum ((fullList B b a z).map (realize t)) = durationSpin b z / t^2 ∧
    Word.bill ((fullList B b a z).map (realize t)) = delaysOdd z := by
  have m := times_word t z
  simp only [fullList,lengthSum,Word.bill,List.map_cons,List.sum_cons,realize,header,
    Gap.time,paid,Bool.false_eq_true,↓reduceIte,durationSpin] at m ⊢
  constructor
  · rw [m.1,← d];ring
  rw [m.2,zero_add]

theorem good_times {t : ℝ} (f : OpenAt t b a z) (B : Op (Infinity X))
    (g : ∀ k, Bnd (sectionOp B k) 1) :
    Word.Regular ((fullList B b a z).map (realize t)) := by
  intro y hy
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hy
  rcases List.mem_cons.mp mem with rfl|j
  · exact ⟨f.1,fun k => qualify (g k)⟩
  obtain ⟨r,e,u⟩ := List.mem_flatMap.mp j
  obtain ⟨l,m⟩ := f.2 r e
  simp only [Visit.plans,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl
  · exact ⟨l,fun k => by
      change UnitBound (slice k (realize 1 r.leave)).2.2
      rw [Visit.leave_op];exact qualify (bound_enter ..).T⟩
  exact ⟨m,fun k => by
    change UnitBound (slice k (realize 1 r.arrive)).2.2
    rw [Visit.arrive_op];exact qualify (bound_enter ..)⟩

end Phase
end HH
