module

public import Holstein.ChargeWords

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

theorem canonical_symbol (a : Letter) {u v : Cell.Spin} (r : u.2 = v.2) :
    symbol (canon a) (u,v) = symbol a (u,v) := by
  rcases a with ⟨b,i,j⟩
  cases b <;> cases i <;> cases j <;> simp [canon,symbol,pick,r]

theorem canonical_mono (w : Text) {u v : Cell.Spin} (r : u.2 = v.2) :
    mono (w.map canon) (u,v) = mono w (u,v) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons,mono_cons,mono_cons,canonical_symbol _ r,ih]

def wordValue (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) (g : Cell.Spin → ℝ)
    (w : Text) := reading X c h (readOp X g * eval X w)
def classical (w : Text) (p : Point) := if total w = 0 then mono w p else 0
def test (g : Cell.Spin → ℝ) (w : Text) (p : Point) := chargeRead g p * classical w p

theorem word_vanish (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) (g : Cell.Spin → ℝ)
    {w : Text} (z : total w ≠ 0) : wordValue X c h g w = 0 := by
  apply read_vanish _ _ z
  have q := (diag_shift (fun i : Spins X => g (pairZ i))).mul (eval_shift X w)
  rw [zero_add] at q
  exact q

theorem test_cont {g : Cell.Spin → ℝ} (u : Continuous g) (w : Text) : Continuous (test g w) := by
  have a : Continuous (chargeRead g) := u.comp (by fun_prop : Continuous (fun p : Point =>
    (p.1.1,p.2.1)))
  unfold test classical
  split_ifs
  · exact a.mul (mono_cont _)
  exact a.mul continuous_const

variable {H : ℝ} {f : ℕ → ℝ} {g : Cell.Spin → ℝ}

theorem dis_limit (e : Aligned c H) (t : Tendsto f atTop (𝓝 H)) :
    Tendsto (fun n => dis (Fin n) c (f n)) atTop (𝓝 0) := by
  simpa only [dis,add_zero] using (size_limit.const_div_atTop 1).add (skew_limit e t)

theorem word_approx (e : Aligned c H) (t : Tendsto f atTop (𝓝 H))
    (u : Continuous g) (d : Masked g) (w : Text) :
    Tendsto (fun n => wordValue (Fin n) c (f n) g w - observe (Fin n) c (f n) (test g w))
      atTop (𝓝 0) := by
  by_cases z : total w = 0
  · obtain ⟨C,D,b⟩ := uniform_static z
    let l := fun p => chargeRead g p * mono (w.map canon) p
    have k : Continuous (chargeRead g) :=
      u.comp (by fun_prop : Continuous (fun p : Point => (p.1.1,p.2.1)))
    have m : Continuous l := k.mul (mono_cont _)
    have p := pinned_zero (g:=fun x => l x - test g w x) e.1 t (m.sub (test_cont u w))
      (fun a b j => by simp only [l,test,classical,z,↓reduceIte,canonical_mono _ (e.2 a b j),sub_self])
    have y : Tendsto (fun n => wordValue (Fin n) c (f n) g w - observe (Fin n) c (f n) l)
        atTop (𝓝 0) := by
      have q := ((dis_limit e t).const_mul C).add (size_limit.const_div_atTop D)
      rw [mul_zero,zero_add] at q
      refine Metric.tendsto_nhds.mpr fun ε he => ?_
      filter_upwards [eventually_gt_atTop 0,q.eventually (gt_mem_nhds he)] with n hn hv
      let : NeZero n := ⟨hn.ne'⟩
      rw [Real.dist_eq,sub_zero]
      exact (b (Fin n) c (f n) g d).trans_lt hv
    simpa only [observe_sub,sub_add_sub_cancel,zero_add] using (y.add p)
  have r : test g w = fun _ => 0 := by funext p;simp [test,classical,z]
  simp only [r,word_vanish _ _ _ _ z,observe_const,sub_zero]
  exact tendsto_const_nhds

end Moment
end HH
