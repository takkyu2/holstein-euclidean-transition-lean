module

public import Holstein.CellLaw

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


theorem delta_mem : exp 2 ∈ Icc (7:ℝ) 8 := by
  have h : exp 2 = exp (1/32)^64 := by
    rw [← exp_nat_mul]
    norm_num
  rw [h]
  constructor
  · exact (show (7:ℝ) ≤ (1/32+1)^64 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _)
  exact (pow_le_pow_left₀ (exp_pos _).le
    (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)) 64).trans
      (by norm_num)

theorem unit_cell (c : ℝ) (hc : 1000000 ≤ c) : CellLaw (exp 2) c :=
  cell_law delta_mem hc

end Cell
end HH
