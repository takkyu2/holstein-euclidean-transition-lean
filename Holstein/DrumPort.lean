module

public import Holstein.DrumFuse

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Period Z8 Glow Globe
variable {L r R n m : ℕ} [NeZero L] {a x y z v w : Sites 2 L} {i : Fin 2}
    {A B : Finset (Roads 2 L)} {F G D : Glow.Field 2 L} {f g : Sites 2 L → ℝ}
    {l j o : List (Sites 2 L)} {X Y : Finset (Sites 2 L)}
    {U V : Glow.Field 2 L → ℝ} {h : Glow.Field 2 L → ℂ} {k t s : ℝ}
open Grove
variable {p : List (Token 2 L)} {b : ℕ} {α γ : Token 2 L} {S : Finset (Finset (Roads 2 L))}
open Wave
variable {Q : Glow.Field 2 L → ℝ} {H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ}

variable {δ C J K Z : Glow.Field 2 L} {I : Submodule ℝ (Glow.Field 2 L)} {u m₁ w₁ : ℝ}
def tariff (k : ℝ) (J : Glow.Field 2 L) (x : Glow.Field 2 L) :=
  ENNReal.ofReal (exp (k*inner ℝ J x-Wave.base k J))

def port (k : ℝ) (U : Glow.Field 2 L → ℝ) (D : Glow.Field 2 L)
    (h : Glow.Field 2 L → ℂ) (C J : Glow.Field 2 L) :=
  observe U (fun y => dipLoss (phased D C h) y * tariff k J y) C

section
omit [NeZero L]

theorem tariff_cont (k : ℝ) (J : Glow.Field 2 L) : Continuous (tariff k J) :=
  ENNReal.continuous_ofReal.comp (by fun_prop)

theorem tariff_fin (k : ℝ) (J : Glow.Field 2 L) (x) : tariff k J x ≠ ⊤ :=
  ENNReal.ofReal_ne_top

theorem tariff_change (k : ℝ) (U : Glow.Field 2 L → ℝ)
    (e : inner ℝ J F = 0) (t : inner ℝ J G = 0) (x) :
    tariff k (J+G) (x+F) * flux U (x+F) = tariff k J x * flux (drift k F G U) x := by
  simp only [tariff,flux,drift,Wave.base,norm_add_sq_real,inner_add_left,inner_add_right,e,t,
    ← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add]
  congr 2
  ring

end

theorem port_one (k : ℝ) (U : Glow.Field 2 L → ℝ) (D C J : Glow.Field 2 L) :
    port k U D (fun _ => 1) C J = observe (drift k C J U) (Wave.defect D) 0 := by
  unfold port observe
  rw [test_drift,zero_add]
  simp only [dipLoss,phased,signal,mul_one,spin_re,tariff]
  rfl

theorem port_nil (k : ℝ) (U : Glow.Field 2 L → ℝ) (D C : Glow.Field 2 L)
    (h : Glow.Field 2 L → ℂ) :
    port k U D h C 0 = observe U (dipLoss (phased D C h)) C := by
  simp [port,tariff,Wave.base]

theorem port_move (k : ℝ) (U : Glow.Field 2 L → ℝ) (D C : Glow.Field 2 L)
    (h : Glow.Field 2 L → ℂ) (a : δ ∈ flat univ)
    (e : inner ℝ J F = 0) (t : inner ℝ J G = 0) :
    port k U D h (C+(F+δ)) (J+G) =
      observe (drift k F G U)
        (fun y => dipLoss (phased D (C+δ) (fun x => h (x+F))) y * tariff k J y) C := by
  have g : δ ∈ space (poles (roots (0:Sites 2 L))) := by
    rw [show space (poles (roots (0:Sites 2 L))) = flat univ from entire _]
    exact a
  unfold port observe Wave.test
  rw [← add_assoc,across _ g]
  refine over_orbit fun z _ => ?_
  simp only [add_right_comm C F z,mul_assoc,tariff_change k U e t,dipLoss,phased,
    show C+z+F-(C+F+δ)=C+z-(C+δ) by abel]

theorem port_turn (k : ℝ) (U : Glow.Field 2 L → ℝ) (D C : Glow.Field 2 L)
    (h : Glow.Field 2 L → ℂ) (a : δ ∈ flat univ)
    (d : J ∈ spanOn Aᶜ) (f : F ∈ spanOn A) (g : G ∈ spanOn A) (b : Bool) :
    port k U D h (C+Globe.turn (F+δ) b) (J+Globe.turn G b) =
      observe (offer k F G U b) (fun y => dipLoss (signed D C F δ h b) y * tariff k J y) C := by
  rw [show Globe.turn (F+δ) b = Globe.turn F b + Globe.turn δ b by cases b <;> simp [Globe.turn,add_comm]]
  exact port_move k U D C h (turn_mem a b)
    (by rw [real_inner_comm,off_inner (turn_mem f b) d])
    (by rw [real_inner_comm,off_inner (turn_mem g b) d])

end Drum
end HH
