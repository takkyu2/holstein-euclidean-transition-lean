module

public import Holstein.PairThermal
public import Holstein.PairMass
public import Holstein.LensSites

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {d m L : ℕ} [NeZero m] [NeZero L] {t β μ c k : ℝ}
    {M : Op (Site (Index d m L))}

def pairCap (d m : ℕ) := 2*(m:ℝ)*(1+8*d:ℝ)^d

def BoundedPair (d m : ℕ) [NeZero m] (t β μ : ℝ) :=
  ∀ᶠ n in atTop, let L := phaseIndex n+3
    pairWeight d m L t β μ ≤ pairCap d m ∧
    Kubo.susceptibility (wire d m L) t β μ ≤ β * (pairCap d m + 2) ∧
    ∃ M, ResolvesPair d m L t β μ M ∧
      ∀ v, 0 ≤ ev v M ∧ ev v M ≤ (1 + Lens.pref m t) * pairCap d m * mass v

theorem short_sum (a : 0 < d) (h : ∀ i j : Box d L,
    |pairing m t β μ i j| ≤ exp (-(sep i j:ℝ)/4)) :
    pairWeight d m L t β μ ≤ pairCap d m := by
  have e : vol (Index d m L) = 2*m*size (Box d L) := by
    simp only [vol,Index,size,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    ring
  rw [pairWeight,pairCap,e,mul_assoc (2*(m:ℝ)),← mul_avg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (avg_le fun i => ?_).trans_eq (avg_const _)
  rw [avg_sum_eq]
  exact (sum_le_sum fun j _ => (le_abs_self _).trans (h i j)).trans (distance_mass a i)

omit [NeZero m] in
theorem short_rows (a : 0 < d) (b : ∀ i j, |M i j| ≤ 1)
    (u : ∀ i j, i ≠ j → Lens.tight false t i j M) (x) :
    ∑ y, |M x y| ≤ (1 + Lens.pref m t) * pairCap d m := by
  have k := Lens.pref_nn m t
  have h (y : Site (Index d m L)) :
      |M x y| ≤ (1 + Lens.pref m t) * exp (-(sep x.2.1 y.2.1:ℝ)/4) := by
    by_cases e : x.2.1 = y.2.1
    · rw [e,sep_self]
      simpa using (b x y).trans (le_add_of_nonneg_right k)
    have i := u _ _ e (x.1,x.2.2) (y.1,y.2.2) (x.1,x.2.2) (y.1,y.2.2)
    simp only [leg,Bool.false_eq_true,ite_false,sub_zero] at i
    exact i.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le)
  refine (sum_le_sum fun y _ => h y).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,sum_const,nsmul_eq_mul,card_univ,← Finset.mul_sum,
    Fintype.card_bool,Fintype.card_fin,Nat.cast_ofNat]
  rw [pairCap,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (distance_mass a x.2.1) (by positivity)

theorem bounded_pair (a : 0 < d) (b : 2 ≤ beta c m t) (h : ShortPair d m c t k)
    (u : Lens.Tracked d m false c t k) :
    BoundedPair d m t (beta c m t) (field m t k) := by
  filter_upwards [h,u] with n i j
  have l := (phase_shape n).1
  obtain ⟨ρ,C,S,M,g,r,o,_⟩ := pair_census l (by linarith only [b] : 1 ≤ beta c m t)
    t (field m t k) d m
  have z := short_sum a (fun x y => (i x y).2)
  have w := (trace_control d m t (field m t k) b _ l).2.2.2.2.2.2.1
  exact ⟨z,w.trans (mul_le_mul_of_nonneg_left (add_le_add_left z _) (by linarith only [b])),
    M,r,fun v => ⟨o.2.2.1 v,small_ev o.1 (short_rows a o.2.1 (j M r)) v⟩⟩

end Z8
end HH
