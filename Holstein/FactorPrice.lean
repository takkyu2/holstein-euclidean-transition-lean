module

public import Holstein.Average
public import Holstein.RuleNet

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (D : Finset V) {U : Finset V} (d : U.card ≤ 3)
open scoped Classical

def fees (G : Net V) (w : (V → S) → Finset V → ℝ) :=
  fun z i => Net.price (w z) i (G.order i)

def localLog (G : Net V) (w : (V → S) → Finset V → ℝ) := average (fees G w)

variable (G : Net V) {w w' : (V → S) → Finset V → ℝ} {z y : V → S}

omit [DecidableEq V] in
theorem small_average {f : V → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ b) :
    |(∑ i, f i)/size V| ≤ b := by
  rw [abs_div,abs_of_pos (size_pos _),div_le_iff₀ (size_pos _)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s:=univ) fun i _ => h i).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm];rfl

theorem log_cap (h : ∀ z, G.Light (w z)) (z : V → S) :
    |localLog G w z| ≤ 1 :=
  small_average (fun _ => G.safe (h _) _ _)

theorem log_lip (h : ∀ z, G.Light (w z)) (q : ∀ z, G.Light (w' z)) {b : ℝ} (m : 0 ≤ b)
    (e : ∀ z C, |w z C-w' z C| ≤ Net.dilute^C.card*b) (z : V → S) :
    |localLog G w z-localLog G w' z| ≤ b := by
  unfold localLog average
  rw [← sub_div,← sum_sub_distrib]
  refine small_average fun i => ?_
  exact (Net.drift_ge _).trans (G.uniform_change (h _) (q _) m (e _) _)

theorem log_collar (h : ∀ z, (lattice d).Light (w z))
    (e : ∀ z y C, Same ((lattice d).halo C) z y → w z C = w y C) (a : Same D z y) :
    ∑ i ∈ D, localLog (lattice d) w (shiftSite i z) ≤
      (∑ i ∈ D, localLog (lattice d) w (shiftSite i y)) + (fence D U).card := by
  let L := lattice d
  have g (v : V) : ∑ i ∈ shiftSet (-v) D, fees L w (shiftSite v z) i ≤
      (∑ i ∈ shiftSet (-v) D, fees L w (shiftSite v y) i) + (fence D U).card := by
    rw [← sub_le_iff_le_add',← sum_sub_distrib]
    have s : Same (shiftSet (-v) D) (shiftSite v z) (shiftSite v y) := by
      intro i k
      rw [mem_shift,sub_neg_eq_add,add_comm] at k
      exact a _ k
    refine (sum_le_sum fun i _ => (le_abs_self _).trans (Net.drift_ge _)).trans ?_
    exact (L.seal_bound (h _) (h _) (fun C t => e _ _ C (fun i b => s i (t b)))).trans
      (Nat.cast_le.mpr (lattice_border D d v))
  unfold localLog
  rw [translated,translated]
  have t := sum_le_sum (s:=univ) fun v _ => g v
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at t
  refine (div_le_div_of_nonneg_right t (size_pos _).le).trans_eq ?_
  rw [add_div]
  exact congrArg (fun a => _ + a) (mul_div_cancel_left₀ ((fence D U).card:ℝ) (size_pos V).ne')

end Gas
end HH
