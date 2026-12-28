module

public import Holstein.SpreadToll

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {n m s : ℕ} {A B : ℝ} {f g h : Sites d L → ℝ} {F G : Glow.Field d L}

theorem three (x y : Sites 3 L) : Move x L (point x) (point y) 30 := by
  obtain ⟨n,h,v⟩ : ∃ n : ℕ, 2^n ≤ L ∧ L < 2*2^n := by
    refine ⟨Nat.log 2 L,Nat.pow_log_le_self 2 (NeZero.ne L),?_⟩
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have g (z : Sites 3 L) := (diffuse h z).expand (y:=x) (R:=L)
    (fun u _ => sep_bound u x) (fee_three n)
  have w := walk (m:=2^n) (by positivity)
    (show front x (2*2^n) y from fun i => ((pos_small ..).trans v).le)
  have p : (3:ℝ)*(↑(2*2^n:ℕ)*toll 3 (2^n)) ≤ 6 := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [(toll_three n).trans (pow_le_one₀ (by norm_num) (by norm_num))]
  have u := w.expand (y:=x) (R:=L) (fun t _ => sep_bound t x) (B:=6) (by rw [Nat.cast_ofNat];exact p)
  exact (((g x).trans u).trans (g y).back).pad le_rfl (by norm_num)

theorem toward (b : 2*2^n < L) {z x : Sites 2 L} (e : sep x z ≤ 2^n) :
    Move z (4*2^n) (pool (2^n) (Loop.lower z (2^n))) (point x) (4+2*n) := by
  have h := (start_ball b).mpr e
  have u := walk (m:=2^n) (by positivity) h
  have t : sep (Loop.lower z (2^n)) z ≤ 2^n := by
    have g : front (Loop.lower z (2^n)) (2^n) z := by
      intro i
      simp only [Loop.pos,Loop.lower,sub_sub_cancel,cyclic_val,Nat.mod_eq_of_lt (by omega : 2^n<L)]
      exact le_rfl
    rw [Loop.reverse];exact front_near g
  refine Move.trans (A:=4) (g:=pool (2^n) x) ?_ ?_
  · refine u.expand (fun y r => (triangle y (Loop.lower z (2^n)) z).trans (by omega)) ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc _ _ (toll ..),toll_two (by positivity)]
    norm_num
  exact (diffuse (by omega : 2^n ≤ L) x).back.expand
    (fun y r => (triangle y x z).trans (by omega)) (fee_two n).le

end Spread
end HH
