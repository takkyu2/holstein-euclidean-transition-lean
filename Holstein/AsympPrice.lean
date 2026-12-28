module

public import Holstein.TriBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge


def upperHull (f b : ℕ → ℝ) := sSup (Set.range (fun n => f n-b n))

theorem hull_limit {f b : ℕ → ℝ} (a : ∀ n, 0 ≤ b n) (v : Tendsto b atTop (𝓝 0))
    (z : ∃ B, ∀ n, f n ≤ B) (k : ∀ i j, i ≤ j → f i - b i ≤ f j) :
    Tendsto f atTop (𝓝 (upperHull f b)) := by
  have w : BddAbove (Set.range (fun n => f n-b n)) := by
    obtain ⟨B,h⟩ := z
    exact ⟨B,Set.forall_mem_range.mpr fun n => (sub_le_self _ (a n)).trans (h n)⟩
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨_,⟨i,rfl⟩,p⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hx
    exact (eventually_ge_atTop i).mono fun n e => p.trans_le (k _ _ e)
  · filter_upwards [v.eventually_lt_const (sub_pos.mpr hx)] with n g
    have p : f n - b n ≤ upperHull f b := le_csSup w (Set.mem_range_self n)
    linarith

end Tri
end HH
