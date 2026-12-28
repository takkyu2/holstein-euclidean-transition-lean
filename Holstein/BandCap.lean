module

public import Holstein.ThermalBand

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {A Y : Type} {I : A → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    [Fintype Y] [DecidableEq Y] {l : Filter A}
    {L : ∀ a, Layer (I a) Y} {t : A → ℝ} {D b M : ℝ} {H : Op Y}

variable (p : ∀ a, Gap (L a) D) (u : Tendsto t l (𝓝[>] 0)) (q : 0 < b)
    (v : ∀ a, ∑ i, exp (-(L a).E i) ≤ M) (e : Tendsto (fun a => effective (L a)) l (𝓝 H))
    (h : Hᵀ = H)
include p u q

theorem cap_limit [Nonempty Y] (M : ℝ) (e : Tendsto (fun a => effective (L a)) l (𝓝 H))
    (h : Hᵀ = H) :
    Tendsto (boundZ L t D M b) l (𝓝 (sumZ H b)) := by
  have y := ((tendsto_const_nhds (x:=b*rate D)).mul (u.mono_right nhdsWithin_le_nhds)).rexp
  have j := (temp u q).atTop_div_const (by norm_num : (0:ℝ) < 4)
  have r := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp j)).mul_const M
  have g := zlim (fun a => effective_T (p a)) h e b
  have a := y.mul (g.add r)
  rw [mul_zero,Real.exp_zero,one_mul,zero_mul,add_zero] at a
  exact a

include v in
theorem cap_le :
    ∀ᶠ a in l, measured L t b a ≤ boundZ L t D M b a := by
  have w := u.mono_right nhdsWithin_le_nhds
  have k : ∀ᶠ a in l, (2+8*D)*t a ≤ 1 :=
    (w.const_mul _).eventually_le_const (by rw [mul_zero];exact zero_lt_one)
  filter_upwards [u.eventually eventually_mem_nhdsWithin,w.eventually_le_const zero_lt_one,k,
    (temp u q).eventually (eventually_ge_atTop 2)] with a g j k m
  refine (partition_upper (p a) g j k q m).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (v a) (exp_pos _).le)) (exp_pos _).le

end Schur
end HH
