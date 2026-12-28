module

public import Holstein.DrumBalance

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
def phased (D C : Glow.Field 2 L) (h : Glow.Field 2 L → ℂ) (X) :=
  signal D (X-C) * h X

def signed (D C F δ : Glow.Field 2 L) (h : Glow.Field 2 L → ℂ) (b : Bool) :=
  phased D (C + Globe.turn δ b) (fun y => h (y+Globe.turn F b))

def fuse (l : List (Sites 2 L)) (k : ℝ) (F G δ D : Glow.Field 2 L)
    (U : Glow.Field 2 L → ℝ) (h : Glow.Field 2 L → ℂ) (x) :=
  signal D (-x) * stir (poles l) (offer k F G U) (signed D 0 F δ h) x

section
omit [NeZero L]

theorem Cap.phased (a : Cap h 1) (D C : Glow.Field 2 L) : Cap (Drum.phased D C h) 1 := by
  refine ⟨((signal_cap D).cont.comp (continuous_id.sub continuous_const)).mul a.cont,fun y => ?_⟩
  rw [Drum.phased,norm_mul,signal,spin_norm,one_mul];exact a.le _

theorem Cap.signed (a : Cap h 1) (D C F δ : Glow.Field 2 L) (b : Bool) :
    Cap (Drum.signed D C F δ h b) 1 := by
  have c : Cap (fun y => h (y+Globe.turn F b)) 1 :=
    ⟨a.cont.comp (continuous_id.add continuous_const),fun _ => a.le _⟩
  exact c.phased ..

theorem signed_conj (d : Mirror h) (D F δ : Glow.Field 2 L) (x) :
    signed D 0 F δ h true (-x) = conj (signed D 0 F δ h false x) := by
  simp only [signed,phased,Globe.turn,Bool.cond_true,Bool.cond_false,zero_add,← neg_add]
  rw [show -x - -δ = -(x-δ) by abel,mirror_signal,d,map_mul]

theorem signed_move (D C F δ : Glow.Field 2 L) (h : Glow.Field 2 L → ℂ) :
    signed D C F δ h = fun b x => signal D (-C) * signed D 0 F δ h b x := by
  funext b y
  simp only [signed,phased,zero_add,← mul_assoc,← signal_add,
    show y-(C+Globe.turn δ b) = -C+(y-Globe.turn δ b) by abel]

end

theorem phased_fuse (l : List (Sites 2 L)) (k : ℝ) (F G δ D C : Glow.Field 2 L)
    (U : Glow.Field 2 L → ℝ) (h : Glow.Field 2 L → ℂ) :
    phased D C (fuse l k F G δ D U h) =
    stir (poles l) (offer k F G U) (signed D C F δ h) := by
  rw [signed_move D C,stir_times]
  funext x
  simp only [phased,fuse,← mul_assoc,← signal_add,show x-C+ -x = -C by abel]

theorem Cap.fuse (a : Cap h 1) (e : ∀ b, Ready (poles l) (offer k F G U b))
    (δ D : Glow.Field 2 L) : Cap (Drum.fuse l k F G δ D U h) 1 := by
  have r := stir_cap e (a.signed D 0 F δ)
  refine ⟨((signal_cap D).cont.comp continuous_neg).mul r.cont,fun z => ?_⟩
  rw [Drum.fuse,norm_mul,signal,spin_norm,one_mul];exact r.le _

theorem Mirror.fuse (d : Mirror h) (a : Cap h 1)
    (e : ∀ b, Ready (poles l) (offer k F G U b)) (t : Twin U U)
    (δ D : Glow.Field 2 L) : Mirror (Drum.fuse l k F G δ D U h) :=
  Mirror.mul (fun x => mirror_signal D (-x)) (stir_mirror e
    (fun b => (a.signed _ _ _ _ b).cont) (t.drift_of k F G) (signed_conj d D F δ))

end Drum
end HH
