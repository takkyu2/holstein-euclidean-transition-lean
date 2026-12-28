module

public import Holstein.ChargeTrace

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {d m L K : ℕ} [NeZero m] [NeZero L]

theorem at_limit {t μ β : ℝ} (h : 3 ≤ L) (hb : 1 ≤ β)
    (f : ∀ k, Basis (Index d m L) k → ℝ)
    (a : ∀ k s, |f k s| ≤ 1)
    (b : ∀ i j (h : i ≤ j) s, f j (grow h s) = f i s) :
    ∃ z, Tendsto (fun k => sampleAt d m L t β μ k (f k)) atTop (𝓝 z) := by
  obtain ⟨z,w⟩ := observed (t:=t) (budget d m h) hb μ (compatible_diag f a b)
  choose U l using fun k => exists_frame k (wire d m L) t
  refine ⟨z,((w U l).2).congr' (Eventually.of_forall fun k => ?_)⟩
  exact (trace_average (ham_sym ..) ((l k).eigen μ) β (f k)).symm

theorem staggered_limit {t μ β : ℝ} (h : 3 ≤ L) (hb : 1 ≤ β)
    (i j : Box d L) : Tendsto (charged m t β μ i j) atTop (𝓝 (staggered m t β μ i j)) := by
  have a (k : ℕ) (x : Basis (Index d m L) k) : |chargeProduct m k i j x| ≤ 1 := by
    rw [chargeProduct,abs_mul]
    exact (mul_le_mul (stagger_box _) (stagger_box _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  obtain ⟨z,v⟩ := at_limit (t:=t) (μ:=μ) h hb (fun k => chargeProduct m k i j)
    a (fun _ _ _ _ => rfl)
  rw [staggered,(show Tendsto (charged m t β μ i j) atTop (𝓝 z) from v).limUnder_eq]
  exact v

end Z8
end HH
