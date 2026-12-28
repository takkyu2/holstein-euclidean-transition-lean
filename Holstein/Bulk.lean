module

public import Holstein.Seams

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Heat

variable {d m l L q : ℕ} [NeZero m] [NeZero l] [NeZero L]
variable {β : ℝ}

def fraction (d l L : ℕ) : ℝ := ((((L/l)*l : ℕ):ℝ) / (L:ℝ)) ^ d

omit [NeZero L] [NeZero l] in
theorem fraction_limit (d : ℕ) (hl : 3 ≤ l) :
    Tendsto (fun n => fraction d l (n+3)) atTop (𝓝 1) := by
  have lt : Tendsto (fun n : ℕ => ((n+3 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have h := (lt.const_div_atTop (l:ℝ)).const_sub 1
  rw [sub_zero] at h
  have q : Tendsto (fun n : ℕ => (((n+3)/l*l : ℕ):ℝ)/((n+3:ℕ):ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
    · intro n
      have e := Nat.div_add_mod (n+3) l
      rw [Nat.mul_comm] at e
      have u : n+3 ≤ (n+3)/l*l + l := by
        have := Nat.mod_lt (n+3) (by omega : 0 < l)
        omega
      have p : 0 < ((n+3 : ℕ):ℝ) := by positivity
      dsimp
      rw [sub_le_iff_le_add,← add_div,le_div_iff₀ p,one_mul]
      exact_mod_cast u
    · intro n
      dsimp
      rw [div_le_iff₀ (by positivity : 0 < ((n+3 : ℕ):ℝ)),one_mul]
      exact_mod_cast Nat.div_mul_le_self (n+3) l
  simpa only [fraction,one_pow] using (q.pow d)

theorem pack_fraction (d m : ℕ) [NeZero m] (l L : ℕ) [NeZero L] :
    size (Box d (L/l)) * vol (Index d m l) =
      vol (Index d m L) * fraction d l L := by
  have p : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  simp only [size,vol,Box,Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,fraction,div_pow,mul_pow]
  field_simp

theorem press_upper (d m : ℕ) [NeZero m] (hb : 1 ≤ β) (t μ : ℝ) (n : ℕ) :
    press d m t β μ n ≤ 8*(m+2*(d:ℝ))*|t| + |μ| + 8/β := by
  have p : 0 < β := by linarith
  have hw := budget d m (show 3 ≤ n+3 by omega)
  have q := partition_upper hw hb t μ
  rw [← free_exp hw hb,exp_le_exp,allowance] at q
  have v := vol_pos (Index d m (n+3))
  unfold press
  apply le_of_mul_le_mul_left _ (mul_pos p v)
  rw [mul_add,show β * vol (Index d m (n+3)) * (8/β) = 8*vol (Index d m (n+3)) by
    field_simp]
  linarith

theorem pack_bound (d m : ℕ) [NeZero m] (hb : 1 ≤ β) (t μ : ℝ) (k n : ℕ) :
    fraction d (k+3) (n+3) * (press d m t β μ k - seam d (k+3) t + loss d m t μ)
      ≤ press d m t β μ n + loss d m t μ := by
  have r := torus_le d m (by omega : 3 ≤ k+3) (by omega : 3 ≤ n+3)
    (Nat.div_mul_le_self _ _) hb t μ
  rw [pack_fraction,mul_assoc] at r
  exact le_of_mul_le_mul_left r (vol_pos _)

def bulk (d m : ℕ) [NeZero m] (t β μ : ℝ) :=
  sSup (Set.range fun k => press d m t β μ k - seam d (k+3) t)

theorem finite_lower (d m : ℕ) [NeZero m] (hb : 1 ≤ β) (t μ : ℝ) (k : ℕ) :
    press d m t β μ k - seam d (k+3) t ≤ bulk d m t β μ := by
  refine le_csSup ?_ (Set.mem_range_self k)
  refine ⟨8*(m+2*(d:ℝ))*|t| + |μ| + 8/β,Set.forall_mem_range.mpr fun n => ?_⟩
  exact (sub_le_self _ (by unfold seam; positivity)).trans (press_upper d m hb t μ n)

theorem thermodynamic_limit (d m : ℕ) [NeZero m] (hb : 1 ≤ β) (t μ : ℝ) :
    Tendsto (press d m t β μ) atTop (𝓝 (bulk d m t β μ)) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨_,⟨k,rfl⟩,h⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hy
    have q := (fraction_limit d (show 3 ≤ k+3 by omega)).mul_const
      (press d m t β μ k - seam d (k+3) t + loss d m t μ)
    rw [one_mul] at q
    filter_upwards [q.eventually_const_lt (add_lt_add_left h (loss d m t μ))] with n e
    exact lt_of_add_lt_add_right (e.trans_le (pack_bound d m hb t μ k n))
  · intro y hy
    have lt : Tendsto (fun n : ℕ => ((n+3 : ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
    have q : Tendsto (fun n => seam d (n+3) t) atTop (𝓝 0) := lt.const_div_atTop _
    filter_upwards [q.eventually_lt_const (sub_pos.mpr hy)] with n e
    linarith [finite_lower d m hb t μ n]

end Z8
end HH
