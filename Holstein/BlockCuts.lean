module

public import Holstein.Inset

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

open Z8
variable {d l L N : ℕ} [NeZero l] [NeZero L] {S : Type}

theorem two_sides {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (D : Finset V) (t : V) :
    (∑ v : V, if ¬(v ∈ D ↔ v+t ∈ D) then (1:ℝ) else 0) =
    2 * ∑ v ∈ D, if v+t ∈ D then (0:ℝ) else 1 := by
  have h : (∑ v : V, if v+t ∈ D then (1:ℝ) else 0) = ∑ v : V, if v ∈ D then (1:ℝ) else 0 :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ => rfl
  suffices g :
      ∑ v : V, (if ¬(v ∈ D ↔ v+t ∈ D) then (1:ℝ) else 0) =
        2*(∑ v ∈ D, if v+t ∈ D then (0:ℝ) else 1) +
        (∑ v : V, if v+t ∈ D then (1:ℝ) else 0) -
        ∑ v : V, if v ∈ D then (1:ℝ) else 0 by linarith only [g,h]
  have w : (∑ v ∈ D, if v+t ∈ D then (0:ℝ) else 1) =
      ∑ v : V, if v ∈ D then (if v+t ∈ D then (0:ℝ) else 1) else 0 := by
    rw [← sum_filter];simp
  rw [w,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by split_ifs <;> first | norm_num;done | grind

theorem block_area (e : l ≤ L) (h : 3 ≤ l) (M : Model (Z8.Box d L) S)
    (e' : M.dirs = axes d L) : M.area (block d e) ≤ d * (2*size (Z8.Box d l)/l) := by
  rw [area,leaves,← sum_boole,links,e',sum_product,sum_comm,axis_sum (h.trans e)]
  have g (i : Fin d) :
      (∑ v : Z8.Box d L, if ¬(v ∈ block d e ↔ v+delta i true ∈ block d e) then (1:ℝ) else 0) ≤
        2*size (Z8.Box d l)/l := by
    rw [two_sides,block,sum_map]
    have b (x : Z8.Box d l) :
        (if into d e x+delta i true ∈ block d e then (0:ℝ) else 1) ≤
        if x i = -1 then 1 else 0 := by
      by_cases a : x i = -1
      · simp only [a,ite_true];split <;> simp
      · rw [← straight e h x i a,ite_eq_left (in_block _ _),ite_eq_right a]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => b x) (by norm_num : (0:ℝ)≤2)).trans_eq ?_
    rw [corners]
    ring
  have z := sum_le_sum (s:=univ) (fun i _ => g i)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at z
  exact z

end Tri
end HH
