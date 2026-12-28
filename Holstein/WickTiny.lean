module

public import Holstein.WickBill

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}
variable {p : ℝ} {w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ}
    {k : ℝ} {Y : Finset (Sites d L)} {l : List (Grove.Token d L)}
    {I T : Finset (Roads d L)}

def Tiny (D : Glow.Field d L) := 3*((Fintype.card (Sites d L):ℝ)+1)*‖D‖ ≤ 1/2

omit [NeZero L] in
theorem tiny_zero : Tiny (0 : Glow.Field d L) := by norm_num [Tiny]

omit [NeZero L] in
theorem small_field : ∀ᶠ D : Glow.Field d L in 𝓝 0, Tiny D := by
  let c := 3*((Fintype.card (Sites d L):ℝ)+1)
  filter_upwards [(isOpen_lt (show Continuous (fun D : Glow.Field d L => c*‖D‖) by fun_prop)
    (continuous_const (y:=(1:ℝ)/2))).mem_nhds (x:=0) (by simp)] with D h using le_of_lt h

omit [NeZero L] in
theorem coord (F : Glow.Field d L) (i : Roads d L) : |F i| ≤ ‖F‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  exact single_le_sum (f:=fun j => F j^2) (fun _ _ => sq_nonneg _) (mem_univ _)

theorem Faithful.tiny (f : Faithful v p w) (a : Good v C)
    (u : Tiny D) (θ : Sites d L → ℝ) :
    w (warp C (D + grad θ)) C = w (D + grad θ) C := by
  have g : 3*(C.card+1:ℝ)*‖D‖ ≤ 1/2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (by exact_mod_cast card_le_univ C) le_rfl) (by norm_num)) (norm_nonneg _)) u
  refine f.spin _ _ _ (fun _ => 0) ?_
  intro e k
  simpa only [zero_smul,sub_self,add_zero,Pi.add_apply,PiLp.add_apply] using
    a.physical θ (norm_nonneg _) (fun i _ => coord D i) g k

end Wick
end HH
