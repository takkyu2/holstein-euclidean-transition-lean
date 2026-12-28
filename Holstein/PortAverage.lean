module

public import Holstein.PortReply

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {A : Type} {l : Filter A} {m : A → ℕ} {k : ℕ} {v : Fin k → Letter}
    {t : A → Fin k → ℝ} {u : A → ℂ} {θ : A → ℝ} {U : ℂ} {φ : ℝ}


structure Window (l : Filter A) (m : A → ℕ) (t : A → Fin k → ℝ) : Prop where
  big : Tendsto m l atTop
  gap : ∃ δ > 0, ∀ᶠ i in l, Mesh.legal (List.ofFn (t i)) ∧ δ ≤ Mesh.initial (List.ofFn (t i))

theorem Window.along (f : Window l m t) (v : Fin k → Letter) :
    Along l m (fun i => score (t i) v) (List.ofFn v) := by
  obtain ⟨δ,d,a⟩ := f.gap
  exact ⟨f.big,δ,d,a.mono fun i j => ⟨playable j.1 v,bare _ _,by rw [start_time];exact j.2⟩⟩

theorem mean_limit (D : Book ρ₀) (a : Color) (f : Window l m t) (e : Tendsto u l (𝓝 U))
    (v : Fin k → Letter) (b : Bool) :
    Tendsto (fun i => univ.expect fun x : Fin k → Fin (m i) =>
      (report D a (u i) (-Moment.total (List.ofFn v)) (t i) v x b:ℂ)) l
      (𝓝 ((credit D (shade b U) a *
        Moment.mono (List.ofFn v) (peak D a) : ℝ):ℂ)) := by
  have r := chosen D (f.along v) (shade_limit e b) a
  refine ((Complex.continuous_ofReal.tendsto _).comp r).congr fun i => ?_
  simp only [report,painted,avg_complex,raw_mean,Function.comp_apply]

theorem recombine (D : Book ρ₀) (a : Color) (U : ℂ) (z : ℝ) :
    ((credit D (shade false U) a * z:ℝ):ℂ) +
      ((credit D (shade true U) a * z:ℝ):ℂ) * Complex.I =
       anchor D a U * z := by
  simp only [credit,anchor,massAtPeak,chargeRead,shade,projection,Bool.false_eq_true,
    ↓reduceIte,peak,Complex.ofReal_mul]
  conv_rhs => rw [← Complex.re_add_im (damped _ _)]
  ring

theorem average (D : Book ρ₀) (a : Color) (f : Window l m t) (e : Tendsto u l (𝓝 U))
    (o : Tendsto θ l (𝓝 φ)) (v : Fin k → Letter) :
    Tendsto (fun i => univ.expect (result (m:=m i) D a (u i) (θ i) (t i) v)) l
      (𝓝 (∏ j, signal D a φ (v j))) := by
  let n := -Moment.total (List.ofFn v)
  have c : Continuous (fun x => wave x n) := by unfold wave;fun_prop
  have d : Continuous (anchor D a) := by unfold anchor damped;fun_prop
  have j := (((c.tendsto _).comp o).div ((d.tendsto _).comp e) (anchor_ne D a U)).mul
    ((mean_limit D a f e v false).add ((mean_limit D a f e v true).mul_const Complex.I))
  rw [recombine,← mul_assoc,div_mul_cancel₀ _ (anchor_ne D a U)] at j
  rw [signal_product]
  refine j.congr' ?_
  filter_upwards [f.big.eventually (eventually_ge_atTop n.natAbs)] with i hi
  have g : n ∈ modes (m i) := in_modes.mpr (by omega)
  unfold result
  simp only [n,Pi.div_apply,Function.comp_apply,← mul_expect,expect_add_distrib,← expect_mul,
    show -Moment.total (List.ofFn v) ∈ modes (m i) from g,↓reduceIte]

end Port
end HH
