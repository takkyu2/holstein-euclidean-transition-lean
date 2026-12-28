module

public import Holstein.CutDisc
public import Holstein.HeatShiftC

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J] {e : I → J} {F A : COp J} {D R : ℝ} {E : J → ℝ}

open scoped Classical

def billC (M D R : ℝ) := 2*(exp (D+1/2) * M)/R + exp (-R)*M

theorem compare_cut (he : Function.Injective e) (c : Control A D) (g : ∀ i, 0 ≤ E i)
    (h : ∀ i, i ∉ Set.range e → max ((2*D*R)^2) (2*R) ≤ E i) (r : 1 < R)
    (f : UnitBound F) {M : ℝ} (m : traceZ (fun i => E i / 2) 1 ≤ M) :
    dist (trace (F.submatrix e e * NormedSpace.exp (diagonalC (E ∘ e) + A.submatrix e e)))
      (trace (F * NormedSpace.exp (diagonalC E + A))) ≤ billC M D R := by
  have x := cut_bound (fun j => j ∈ Set.range e) c g
    (fun i u => (le_max_left ..).trans (h i u)) r f
  rw [← separated,split_trace he] at x
  have y := split_tail e E f (s:=R) (fun i u => by linarith only [(le_max_right ..).trans (h i u)])
  rw [dist_eq_norm]
  apply le_trans (b:= ‖_ + trace (F*(exterior e * ray E 1)) - _‖ +
    ‖trace (F*(exterior e * ray E 1))‖) _ (add_le_add
      (x.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m (exp_pos _).le) (by norm_num))
        (by linarith))) (y.trans (mul_le_mul_of_nonneg_left m (exp_pos _).le)))
  exact (le_of_eq (congrArg norm (show _ = _ by abel))).trans (norm_sub_le ..)

theorem billC_limit (M D : ℝ) : Tendsto (billC M D) atTop (𝓝 0) := by
  have u := (tendsto_const_nhds (x:=2*(exp (D+1/2) * M))).div_atTop
    (show Tendsto (fun r : ℝ => r) atTop atTop from tendsto_id)
  have v := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const M
  unfold billC
  simpa only [Function.comp_def,zero_mul,add_zero] using u.add v

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ} {z : Hops X}

def cutZ (w : Edge X → ℝ) (t μ β : ℝ) (z : Hops X)
    (F : ∀ k, COp (Basis X k)) (k : ℕ) :=
  trace (F k * NormedSpace.exp (generator k w t μ β z))

def Compatible (F : ∀ k, COp (Basis X k)) : Prop :=
  (∀ k, UnitBound (F k)) ∧
    ∀ {k l} (h : k ≤ l), (F l).submatrix (grow h) (grow h) = F k

theorem cut_price (hw : Budget w D) (a : Allowed z R) (t μ : ℝ) (b : 0 < β)
    {F : ∀ k, COp (Basis X k)} (f : Compatible F) {r : ℝ} (hr : 1 < r)
    (h : K ≤ L) (large : max ((2*perturbation X D R t μ β*r)^2) (2*r) ≤ β*(K+1)) :
    dist (cutZ w t μ β z F K) (cutZ w t μ β z F L) ≤
      billC (geometric X (β/2)) (perturbation X D R t μ β) r := by
  let E : Basis X L → ℝ := fun i => β*energy i
  have m : traceZ (fun i => E i / 2) 1 ≤ geometric X (β/2) := by
    simp_rw [show (fun i => E i / 2) = (fun i : Basis X L => β/2 * energy i) by
      funext i;unfold E;ring]
    exact traceZ_le X L (by positivity)
  have g := compare_cut (grow_inj h) (control_shift hw a L t μ β)
    (fun i => mul_nonneg b.le (atom_total_nn i))
    (fun i y => large.trans (mul_le_mul_of_nonneg_left (tail_energy h y) b.le))
    hr (f.1 L) m
  rw [f.2 h,shifted_restrict] at g
  exact g

end Product
end HH
