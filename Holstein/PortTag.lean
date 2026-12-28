module

public import Holstein.PortRotate

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {ρ₀ : Option Bool}
variable {A : Type} {l : Filter A} {m : A → ℕ} {k : ℕ} {v : Fin k → Letter}
    {t : A → Fin k → ℝ} {u : A → ℂ} {θ : A → ℝ} {U : ℂ} {φ : ℝ}


def peak (D : Book ρ₀) (a : Color) := Phase.tip D.x D.y D.s (face ρ₀ a)

def portion (o : Option Bool) (r : ℝ) (a : Color) : ℝ :=
  match o with
  | none => massAt r 0 a
  | some _ => 1/4

def massAtPeak (D : Book ρ₀) (a : Color) := portion ρ₀ D.r a

theorem density_pos (D : Book ρ₀) (a : Color) : 0 < massAtPeak D a := by
  cases ρ₀
  · exact massAt_pos D.pos 0 a
  norm_num [massAtPeak,portion]

theorem Junction.make (d : ℕ) (c : ℝ) (e : 1000000 ≤ c) :
    ∃ D : Junction, D.c = c ∧ D.r = Ratio d D.c D.x D.y D.s := by
  obtain ⟨H,x,y,s,h,p,q,_⟩ := center_law d c e
  exact ⟨⟨c,H,x,y,s,Ratio d c x y s,h,p,q,exp_pos _⟩,rfl,rfl⟩

def anchor (D : Book ρ₀) (a : Color) (u : ℂ) :=
  (massAtPeak D a:ℂ) * damped u ((peak D a).1.1,(peak D a).2.1)

theorem anchor_ne (D : Book ρ₀) (a : Color) (u : ℂ) : anchor D a u ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (density_pos D a).ne') (Complex.exp_ne_zero _)

def wave (θ : ℝ) (n : ℤ) := Complex.exp ((n:ℂ) * θ * Complex.I)

theorem wave_unit (θ : ℝ) (n : ℤ) : ‖wave θ n‖ = 1 := by
  simp [wave,Complex.norm_exp]

theorem wave_sum (θ : ℝ) (v : Fin k → Letter) :
    wave θ (-Moment.total (List.ofFn v)) = ∏ j, wave θ (-grade (v j)) := by
  simp only [wave, Moment.total,List.map_ofFn,Fin.sum_ofFn,Function.comp_def,Int.cast_neg,
    Int.cast_sum,← Finset.sum_neg_distrib,Finset.sum_mul,Complex.exp_sum]

def signal (D : Book ρ₀) (a : Color) (θ : ℝ) (v : Letter) :=
  wave θ (-grade v) * symbol v (peak D a)

theorem signal_product (D : Book ρ₀) (a : Color) (θ : ℝ) (v : Fin k → Letter) :
    ∏ j, signal D a θ (v j) =
    wave θ (-Moment.total (List.ofFn v)) * Moment.mono (List.ofFn v) (peak D a) := by
  simp only [signal,prod_mul_distrib,wave_sum,Moment.mono,List.map_ofFn,Function.comp_def,
    Fin.prod_ofFn,Complex.ofReal_prod]

end Port
end HH
