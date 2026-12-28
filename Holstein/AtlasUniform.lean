module

public import Holstein.AtlasCompact

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Atlas

open Word Matrix Heat Flow Macro Moment Port Sew Shard Wall.Model

variable {d m : ℕ} {ρ₀ : Option Bool} {D : Junction} {a : Bool}
    {c k t r u v x y : ℝ} {s : Cell.Spin} {h ℓ : ℕ → ℝ}


theorem outer (b : 1000000 ≤ D.c) (a : Bool) :
    ∃ A : ℝ, ∀ᶠ m : ℕ in atTop, ∀ k ∈ area,
      A ≤ turn a (mark D m k) → Pointwise a D.c m k := by
  by_contra z
  have t (n : ℕ) : ∃ m > n, ∃ k, k ∈ area ∧ (n:ℝ) ≤ turn a (mark D m k) ∧
      ¬Pointwise a D.c m k := by
    by_contra! d
    exact z ⟨n,(eventually_gt_atTop n).mono fun m y => d m y⟩
  obtain ⟨f,g,h,r,s,q⟩ := diagonal t
  obtain ⟨k,j,u,o,v⟩ := isCompact_Icc.tendsto_subseq (x:=h) (fun n => (q n).1)
  have w : Tendsto (fun n => turn a (mark D (g (u n)) (h (u n)))) atTop atTop :=
    tendsto_atTop_mono (fun n => (q (u n)).2.1)
      (tendsto_natCast_atTop_atTop.comp (r.comp o).tendsto_atTop)
  obtain ⟨n,p⟩ := (along b (s.comp o) v j w).exists
  exact (q (u n)).2.2 p

def setAt (D : Junction) (m : ℕ) (a : Bool) (A : ℝ) :=
  area ∩ {k | A ≤ turn a (mark D m k)}

theorem compact (D : Junction) (m : ℕ) (a : Bool) (A : ℝ) :
    IsCompact (setAt D m a A) := by
  have t : Continuous (fun k => turn a (mark D m k)) := by
    unfold mark turn;split <;> fun_prop
  exact isCompact_Icc.inter_right (isClosed_le continuous_const t)

theorem mark_zero (D : Book ρ₀) (m : ℕ) : mark D m (D.h m) = 0 := by simp [mark]
theorem mark_cont (D : Book ρ₀) (m : ℕ) : Continuous (mark D m) := by
  unfold mark;fun_prop

def SingleAt (a : Bool) (c : ℝ) (m : ℕ) (t k : ℝ) :=
  ∃ R : Book (some a), R.c = c ∧ Fits R ∧ |mark R m k| ≤ 1 ∧ Sharp R m t

theorem single_region (b : 1000000 ≤ D.c) (a : Bool) :
    ∃ A : ℝ, ∀ᶠ m : ℕ in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ k ∈ setAt D m a A, SingleAt a D.c m t k := by
  obtain ⟨A,g⟩ := outer b a
  refine ⟨A,?_⟩
  filter_upwards [g] with m y
  refine Relay.compact_eventually (compact D m a A) ?_
  intro x f
  obtain ⟨R,i,p,e,j⟩ := y x f.1 f.2
  have r : |mark R m x| < 1 := by rw [← e,mark_zero,abs_zero];norm_num
  have u := (mark_cont R m).abs.continuousAt.tendsto.eventually_lt_const r
  filter_upwards [j.prod_mk u] with z q
  exact ⟨R,i,p,q.2.le,q.1⟩

end Atlas
end HH
