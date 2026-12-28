module

public import Holstein.SharedMark

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Mark

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} [NeZero m]

theorem coincidence (i j : I) (h : j ≠ i) :
    univ.expect (fun x : I → Fin m => if x i = x j then (1:ℝ) else 0) = 1/(m:ℝ) := by
  let p := Equiv.piSplitAt i (fun _ => Fin m)
  let F (x : I → Fin m) := if x i = x j then (1:ℝ) else 0
  rw [← Fintype.expect_equiv p.symm (fun u => F (p.symm u)) F (fun _ => rfl),
    ← univ_product_univ,expect_product,expect_comm]
  simp only [F,p,Equiv.piSplitAt_symm_apply,↓reduceDIte,h]
  simp_rw [Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq',Fintype.card_fin]
  simp [sum_const,nsmul_eq_mul]
  have a : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

def repeats (x : I → Fin m) (i : I) :=
  ∑ j ∈ univ.erase i, if x i = x j then (1:ℝ) else 0

def bill (x : I → Fin m) := (∑ i, repeats x i)/2

omit [NeZero m] in
theorem nonneg (x : I → Fin m) (i : I) : 0 ≤ repeats x i :=
  sum_nonneg (fun _ _ => by split <;> norm_num)

omit [NeZero m] in
theorem bill_nonneg (x : I → Fin m) : 0 ≤ bill x :=
  div_nonneg (sum_nonneg fun i _ => nonneg x i) (by norm_num)

omit [NeZero m] in
theorem repeat_lower (x : I → Fin m) {i j : I} (h : i ≠ j) (r : x i = x j) :
    1 ≤ repeats x i := by
  have s : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  simpa only [r,ite_true,repeats] using
    (single_le_sum (f:=fun a => if x i = x a then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) s)

omit [NeZero m] in
theorem bill_large (x : I → Fin m) (h : ¬Function.Injective x) : 1 ≤ bill x := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,r,d⟩ := h
  have a := repeat_lower x d r
  have b := repeat_lower x d.symm r.symm
  have l := single_le_sum (f:=repeats x) (fun k _ => nonneg x k)
    (mem_erase.mpr ⟨d.symm,mem_univ j⟩)
  unfold bill
  rw [← add_sum_erase univ (repeats x) (mem_univ i)]
  linarith

def collision (k m : ℕ) : ℝ := k * ((k-1:ℕ):ℝ) / (2*m)

theorem bill_mean :
    univ.expect (bill (I:=I) (m:=m)) = collision (Fintype.card I) m := by
  have g (i : I) : univ.expect (fun x : I → Fin m => repeats x i) =
      ((Fintype.card I-1:ℕ):ℝ) * (1/(m:ℝ)) := by
    unfold repeats
    rw [expect_sum_comm]
    have r := sum_congr (s₁:=univ.erase i) (s₂:=univ.erase i) rfl
      (fun j hj => coincidence (m:=m) i j (ne_of_mem_erase hj))
    rw [r,sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul]
  unfold bill
  rw [← expect_div,expect_sum_comm]
  simp only [g,sum_const,card_univ,nsmul_eq_mul,collision]
  ring

end Mark
end HH
