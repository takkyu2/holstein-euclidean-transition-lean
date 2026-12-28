module

public import Holstein.Schatten
public import Holstein.FullTests

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {t μ D β : ℝ} {w : Edge X → ℝ} {U : Op (Basis X K)}

def net (s : Basis X K) : ℤ :=
  ∑ i, if (s i).1.1 then 0 else if (s i).1.2 then 1 else -1

def oddSector (s : Basis X K) : Bool := net s % 2 == 1

omit [DecidableEq X] in
theorem net_total (s : Basis X K) : (net s : ℝ) = total s := by
  rw [net,total,Int.cast_sum]
  exact sum_congr rfl fun i _ => by
    cases a : (s i).1.1 <;> cases b : (s i).1.2 <;> simp [charge,a,b,sign]

omit [DecidableEq X] in
theorem contains_single (s : Basis X K) (h : oddSector s) : ∃ i, (s i).1.1 = true := by
  by_contra! p
  have q (i : Site X) : (s i).1.1 = false := Bool.eq_false_iff.mpr (p i)
  have eq : net s = 2 * (∑ i, (if (s i).1.2 then (1:ℤ) else 0)) -
      (Fintype.card (Site X) : ℤ) := by
    rw [net,Finset.mul_sum]
    have c : (Fintype.card (Site X) : ℤ) = ∑ _i : Site X, (1:ℤ) := by simp
    rw [c,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by cases z : (s i).1.2 <;> norm_num [q,z]
  have r : Fintype.card (Site X) = 2 * Fintype.card X := by simp [Site]
  simp only [oddSector,beq_iff_eq] at h
  rw [r] at eq
  push_cast at eq
  omega

omit [DecidableEq X] in
theorem odd_cost (s : Basis X K) (h : oddSector s) : 1/2 ≤ energy s := by
  obtain ⟨i,r⟩ := contains_single s h
  refine le_trans (b:=atom (s i)) ?_ (single_le_sum (f:=fun j => atom (s j))
    (fun _ _ => atom_nonneg _) (mem_univ i))
  rw [atom,ite_eq_left r]
  exact le_add_of_nonneg_left (by positivity)

variable [Nonempty X]

omit [DecidableEq X] in
theorem sector_label {s q : Basis X K} (h : density s = density q) :
    oddSector s = oddSector q := by
  have e : (net s : ℝ) = (net q : ℝ) := by
    rw [net_total,net_total,density_total,density_total,h]
  rw [oddSector,oddSector,show net s = net q by exact_mod_cast e]

theorem odd_gap (hw : Budget w D) (a : Frame w t U) (s : Basis X K) (h : oddSector s)
    (small : allowance X D t μ ≤ 1/48) :
    3/8 ≤ ev (U s) (ham K w t μ) := by
  have p : 1/2 ≤ cost (U s) := by
    rw [cost,mean_diag,← mean_const (a.norm s) (1/2)]
    apply sum_le_sum
    intro i _
    by_cases v : U s i = 0
    · simp [v]
    exact mul_le_mul_of_nonneg_right (odd_cost i ((sector_label (a.2 s i v)).trans h))
      (sq_nonneg _)
  linarith only [small,p,(abs_le.mp (atom_control hw (a.norm s) t μ)).2]

end Word
end HH
