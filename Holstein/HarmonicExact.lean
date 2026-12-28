module

public import Holstein.HarmonicTrace

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]

theorem exact_pair (R : Trial ρ₀) [NeZero R.m] (s : 2*(R.m+1) < N) (ht : 0 < R.t)
    (h : 3 ≤ L) (u : ℝ) {x y : Sites d L} (p : x ≠ y) :
    (∑ f : Tri.Config d N L, waveField (dipole x y) f *
      ((tray R (u / slope R.D) f : ℂ) * fullWeight R u f)) =
      (↑((quantum R.D.s.2)⁻¹^2 *
        ∑ i, ∑ j, kernel (HH.ham R.K (Z8.wire d R.m L) R.t (Z8.field R.m R.t (atU R u)))
          R.time i j * Z8.transferPair R.m R.K x y i j):ℂ) := by
  simp only [fullWeight,styleU,← Complex.ofReal_div,Sew.reading R _ _ (physical d R.m L),
    physical_exp R h d]
  rw [character_trace R s (u/slope R.D) (only_one x y),packed_dipole R p]
  simp only [Finset.mul_sum,Complex.ofReal_sum]
  refine Fintype.sum_equiv (change (arrange d R.m L)) _ _ fun i =>
    Fintype.sum_equiv (change (arrange d R.m L)) _ _ fun j => ?_
  have q : total (change (arrange d R.m L) i) = numberQ i :=
    (Fintype.sum_equiv (arrange d R.m L) _ _ fun v => by rw [change_here]).symm
  rw [field_entry R ht,q]
  simp only [complexify,map_apply,rel_at,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  ring

theorem radius_pos (D : Book ρ₀) : 0 < quantum D.s.2 := by
  have h : 0 < D.s.2 := by linarith [D.latitude]
  unfold quantum
  positivity

end Period
end HH
