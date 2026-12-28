module

public import Holstein.PortNorm

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {m k : ℕ} {t : Fin k → ℝ} {v : Fin k → Letter}
    (D : Book ρ₀) (a : Color) (u : ℂ) (θ : ℝ)


def chargePair (j : Conf (Fin m) Label) : Cell.Spin :=
  ((∑ x, zsite (j (false,x)))/size (Fin m), (∑ x, zsite (j (true,x)))/size (Fin m))

def chargeCap (m : ℕ) (D : Book ρ₀) (a : Color) (u : ℂ) :=
  ∑ j : Conf (Fin m) Label, ‖multiplier D a u (chargePair j)‖

def guardNorm (m : ℕ) (D : Book ρ₀) (a : Color) (u : ℂ) :=
  ‖(partAt D m:ℂ)⁻¹‖ * (chargeCap m D a u * Phase.allowance D.s.2 m)

theorem continuous_guard (m : ℕ) : Continuous (guardNorm m D a) := by
  unfold guardNorm chargeCap multiplier
  fun_prop

theorem guarded (m K : ℕ) [NeZero m] :
    OpBound (full m K D a u θ) (guardNorm m D a u) := by
  let f := fun i : Basis (Fin m) K => multiplier D a u (readZ (number i))
  have d : OpBound (diagonal f) (chargeCap m D a u) := by
    refine Product.op_diag _ (sum_nonneg fun _ _ => norm_nonneg _) fun i => ?_
    change ‖multiplier D a u (chargePair (fun x : Site (Fin m) => (i x).1))‖ ≤ _
    exact single_le_sum (f:=fun j : Conf (Fin m) Label => ‖multiplier D a u (chargePair j)‖)
      (fun _ _ => norm_nonneg _) (mem_univ (fun x : Site (Fin m) => (i x).1))
  have e (n : ℤ) : OpBound (wave θ n • complexify
      (sectionOp (Port.uncut ρ₀ (Fin m) (wc D.x D.y) D.s.2 a n) K)) (|(quantum D.s.2)⁻¹|^n.natAbs) := by
    simpa only [wave_unit,one_mul] using Product.op_scale
      (op_complex (uncut_cap ρ₀ (Fin m) (wc D.x D.y) D.s.2 a n K)) (wave θ n)
  have b := (Product.op_sum (s:=modes m) (fun n _ => e n)).mono
    (show _ ≤ Phase.allowance D.s.2 m from le_add_of_nonneg_left zero_le_one)
  exact Product.op_scale (d.mul b) _

theorem stable_guard {A : Type} {l : Filter A} {u : A → ℂ} {U : ℂ}
    (m : ℕ) [NeZero m] (e : Tendsto u l (𝓝 U)) :
    ∀ᶠ i in l, ∀ K θ, OpBound (full m K D a (u i) θ) (guardNorm m D a U + 1) := by
  filter_upwards [(((continuous_guard D a m).tendsto U).comp e).eventually_le_const
    (lt_add_one _)] with i j K θ
  exact (guarded D a (u i) θ m K).mono j

end Port
end HH
