module

public import Holstein.MaskGrid
public import Holstein.ChargeProbe

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]

def serial (o : Option Bool) {m K L : ℕ} (w : ℝ) (a : Sites d L → Color) (x : Basis (Z8.Index d m L) K) :=
  ∏ i, portionZ o w (a i) (readZ (number (Z8.blockCell x i)))

def fullMask {m K L : ℕ} (w : ℝ) (a : Sites d L → Color) (x : Basis (Z8.Index d m L) K) :=
  serial none w a x

theorem weight_at (R : Trial ρ₀) [NeZero R.m] (ht : 0 < R.t) (u : ℝ)
    (i : Basis (Z8.Index d R.m L) R.K) :
    kernel (HH.ham R.K (Z8.wire d R.m L) R.t (Z8.field R.m R.t (atU R u))) R.time i i =
      exp (u/slope R.D*(total i/R.m))*kernel (refH R d L) R.time i i := by
  have e : HH.ham R.K (Z8.wire d R.m L) R.t (Z8.field R.m R.t (atU R u)) =
      refH R d L - increment R u • diagonal total := by
    rw [offset,refH,HH.ham,HH.ham,add_smul,sub_add_eq_sub_sub]
  rw [e,refH,kernel_field (ham_sym ..) (conserve _ _ _ _),diagonal_mul,chart R ht]

theorem exact_color (R : Trial ρ₀) [NeZero R.m] (s : 2*R.m < N) (ht : 0 < R.t)
    (h : 3 ≤ L) (u : ℝ) (a : Sites d L → Color) :
    (∑ y : Sites d L → Tri.Dial N, (tray R (u / slope R.D) (dialAt a y) : ℂ) *
      fullWeight R u (dialAt a y)) =
      ((∑ i, serial ρ₀ (wc R.D.x R.D.y) a i *
        kernel (HH.ham R.K (Z8.wire d R.m L) R.t (Z8.field R.m R.t (atU R u))) R.time i i : ℝ) : ℂ) := by
  simp only [fullWeight,styleU,← Complex.ofReal_div,Sew.reading R _ _ (physical d R.m L),
    physical_exp R h d]
  rw [integrate_color R s (u/slope R.D) a,Complex.ofReal_sum]
  refine Fintype.sum_equiv (change (arrange d R.m L)) _ _ fun i => ?_
  have q : total (change (arrange d R.m L) i) = numberQ i :=
    (Fintype.sum_equiv (arrange d R.m L) _ _ fun v => by rw [change_here]).symm
  have c : serial ρ₀ (wc R.D.x R.D.y) a (change (arrange d R.m L) i) = fieldMask R a i := rfl
  rw [weight_at R ht,q,c,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,rel_at]
  simp only [complexify,map_apply,Complex.ofReal_exp]
  ring

end Period
end HH
