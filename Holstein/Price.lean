module

public import Holstein.LogZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

section Bound

variable {I : Type} [Fintype I] {p f g : I → ℝ} {c a : ℝ}

theorem linear (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (q : ∀ i, f i ≤ c * g i + a) :
    (∑ i, p i * f i) ≤ c * (∑ i, p i * g i) + a := by
  refine (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (q i) (hp i)).trans_eq ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,h,one_mul,Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem abs_linear (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (q : ∀ i, |f i| ≤ c * g i + a) :
    |∑ i, p i * f i| ≤ c * (∑ i, p i * g i) + a := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp_rw [abs_mul,fun i => abs_of_nonneg (hp i)]
  exact linear hp h q

end Bound

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

theorem energy_log (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :
    logZ (diagonal (energy (I:=X) (K:=K))) 1 ≤ 16*size X := by
  let v := frame (diagonal (energy (I:=X) (K:=K)))
  have g : Ortho v := (complete (diagonal_transpose _)).1
  have j (i) := atom_Jensen (g.mass_eq i) 1
  have h : Z (diagonal energy) v 1 ≤ exp (16*size X) := by
    refine (sum_le_sum (s:=univ) fun i _ => j i).trans ?_
    rw [sum_comm]
    have c := atom_Z X (geom_high (β:=1) (by norm_num)) K
    refine le_trans ?_ (c.trans_eq (by unfold vol; congr 1; ring))
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul,show ∑ s, v s i ^ 2 = 1 from g.T.mass_eq i,one_mul]
  exact (Real.log_le_iff_le_exp (Z_pos ..)).mpr h

def bound (D t : ℝ) (X : Type) [Fintype X] := 5000 * D^2 * t^2 * size X

theorem expense (hw : Budget w D) (hh : |h| ≤ D) (hs : s ∈ Set.Icc 0 (t^2))
    (hx : x ∈ Set.Icc 0 t) {u : Vec (Basis X K)} (hu : mass u = 1) :
    cost u / 2 - bound D t X ≤ ev u (flow K w s h x) := by
  have f := flow_perturb hw hu hh hs hx
  have a : x * ev u (kinetic K w) ≤ 4096 * D^2 * t^2 * size X + cost u / 2 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hx.1).trans
      ((mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)).trans
        (hw.young hu (hx.1.trans hx.2)))
  have c : D*t^2*size X ≤ D^2*t^2*size X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith [hw.1] : D ≤ D^2) (sq_nonneg _)) (size_nn _)
  rw [flow_value]
  unfold bound
  linarith only [c,a,f,le_abs_self ((s-x^2)*ev u (bonus K w)),
    le_abs_self ((s*h)*ev u (diagonal total)),mul_nonneg
      (mul_nonneg (sq_nonneg D) (sq_nonneg t)) (size_nn X)]

theorem trial_cost (hw : Budget w D) (hh : |h| ≤ D) (hs : s ∈ Set.Icc 0 (t^2))
    (hx : x ∈ Set.Icc 0 t) (K : ℕ) :
    bottom (flow K w s h x) ≤ bound D t X := by
  let i : Basis X K := fun _ => vac false
  let v : Vec (Basis X K) := Pi.single i 1
  have hv : mass v = 1 := mass_basis i
  have vc : cost v = 0 := by
    rw [cost,ev_basis,diagonal_apply_eq]
    simp [energy,i,atom,vac]
  have kv : ev v (kinetic K w) = 0 := (ev_basis i _).trans (vacuum_kin i w)
  have f := flow_perturb hw hv hh hs hx
  refine ((wins _).2 v hv).trans ?_
  rw [flow_value,vc,kv]
  have c : D*t^2*size X ≤ D^2*t^2*size X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith [hw.1] : D ≤ D^2) (sq_nonneg _)) (size_nn _)
  unfold bound
  linarith only [c,f,neg_le_abs ((s-x^2)*ev v (bonus K w)),
    neg_le_abs ((s*h)*ev v (diagonal total)),mul_nonneg
      (mul_nonneg (sq_nonneg D) (sq_nonneg t)) (size_nn X)]

end Flow
end HH
