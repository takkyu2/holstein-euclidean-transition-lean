module

public import Holstein.TriTail

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L] [NeZero N]
variable {E : Correction d N L} {u v : ℝ}
variable (p : Meeting c H x y s)


theorem stationarity (E : Correction d N L) (v : ℝ) (i : Z8.Box d L)
    (F : Config d N L → ℝ) :
    (law p E v).avg (fun z => F (shiftSite i z)) = (law p E v).avg F := by
  let e : Equiv.Perm (Config d N L) :=
    ⟨shiftSite i,shiftSite (-i),fun z => by rw [shift_shift]; funext j; simp [shiftSite],
      fun z => by rw [shift_shift]; funext j; simp [shiftSite]⟩
  refine Fintype.sum_equiv e _ _ fun z => ?_
  simp only [e,Equiv.coe_fn_mk,law_price,full_shift]

theorem return_upper (E : Correction d N L) (v : ℝ) :
    (ensemble p E v).pressure ≤ log (size (Spin N)) +
      (law p E v).avg (ensemble p E v).siteReturn := by
  let M := ensemble p E v
  let q := law p E v
  have t : q.avg (M.energy univ) = size (Z8.Box d L) * q.avg M.siteReturn := by
    rw [show M.energy univ = fun z => ∑ i, M.siteReturn (shiftSite i z) from
      funext M.full_energy,q.sum]
    simp only [q,stationarity,sum_const,card_univ,nsmul_eq_mul,size]
  have a := law_comparison (W:=fun _ => 0) q (available d N L) (fun _ _ => trivial)
  simp only [q.const,normZ,share,↓reduceIte,exp_zero,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fun,Nat.cast_pow,log_pow,mul_one,add_zero] at a
  apply le_of_mul_le_mul_left _ (size_pos (Z8.Box d L))
  rw [Wall.Model.pressure,mul_div_cancel₀ _ (size_pos _).ne',← boltz_exact _ (available d N L),
    mul_add]
  refine add_le_add ?_ t.le
  simp only [size,Fintype.card_fun,Nat.cast_pow] at a ⊢
  exact a

end Tri
end HH
