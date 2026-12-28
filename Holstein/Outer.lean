module

public import Holstein.Width

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat Macro

variable {d m : ℕ} [NeZero m] {c t k B lo hi μ : ℝ}

theorem Window.left (p : Window d m c t k B lo hi) (h : μ ≤ field m t (testField c k (-B) m))
    (n : ℕ) : rho d m t (beta c m t) μ n < lo := by
  have g := (density_strict (budget d m (show 3 ≤ n+3 by omega))
    (by linarith [p.2.1] : 1 ≤ beta c m t) t).monotone h
  exact g.trans_lt (p.2.2.2.2.1 n _ le_rfl)

theorem Window.right (p : Window d m c t k B lo hi) (h : field m t (testField c k B m) ≤ μ)
    (n : ℕ) : hi < rho d m t (beta c m t) μ n := by
  have g := (density_strict (budget d m (show 3 ≤ n+3 by omega))
    (by linarith [p.2.1] : 1 ≤ beta c m t) t).monotone h
  exact (p.2.2.2.2.2 n _ le_rfl).trans_le g

theorem Window.outer_sides (p : Window d m c t k B lo hi) {a b : ℝ}
    (l : HasDerivWithinAt (bulk d m t (beta c m t)) a (Set.Iio μ) μ)
    (r : HasDerivWithinAt (bulk d m t (beta c m t)) b (Set.Ioi μ) μ) :
    (μ ≤ field m t (testField c k (-B) m) → a ≤ lo) ∧
    (field m t (testField c k B m) ≤ μ → hi ≤ b) ∧
    (μ < field m t (testField c k (-B) m) → b ≤ lo) ∧
    (field m t (testField c k B m) < μ → hi ≤ a) := by
  have hb : 1 ≤ beta c m t := by linarith [p.2.1]
  refine ⟨fun h => (left_iff d m t hb l _).mpr ?_,
    fun h => (right_iff d m t hb r _).mpr ?_,fun h => ?_,fun h => ?_⟩
  · exact fun _ w _ e => Eventually.of_forall fun n => (p.left (e.le.trans h) n).trans w
  · exact fun _ w _ e => Eventually.of_forall fun n => w.trans (p.right (h.trans e.le) n)
  · by_contra! v
    obtain ⟨y,a,g⟩ := (((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const h).and
      (right_read d m t hb r v (lt_add_one b))).exists
    obtain ⟨n,u,_⟩ := g.exists
    exact (p.left a.le n).asymm u
  · by_contra! v
    obtain ⟨y,a,g⟩ := (((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt h).and
      (left_read d m t hb l (sub_one_lt a) v)).exists
    obtain ⟨n,_,u⟩ := g.exists
    exact (p.right a.le n).asymm u

def InBand (d m : ℕ) [NeZero m] (c t k B lo hi : ℝ) :=
  Window d m c t k B lo hi ∧
  ∀ μ, ∃ a b, HasDerivWithinAt (bulk d m t (beta c m t)) a (Set.Iio μ) μ ∧
    HasDerivWithinAt (bulk d m t (beta c m t)) b (Set.Ioi μ) μ ∧ a ≤ b ∧
    (0 < μ → 0 ≤ a ∧ b ≤ 1) ∧
    (μ < field m t (testField c k (-B) m) → b ≤ lo) ∧
    (field m t (testField c k B m) < μ → hi ≤ a)

theorem Window.band (p : Window d m c t k B lo hi) : InBand d m c t k B lo hi := by
  have hb : 1 ≤ beta c m t := by linarith [p.2.1]
  refine ⟨p,fun μ => ?_⟩
  obtain ⟨a,b,l,r,h⟩ := side_derivatives d m t hb μ
  exact ⟨a,b,l,r,h,fun z => side_at_positive d m t hb z l r,(p.outer_sides l r).2.2⟩

end Z8
end HH
