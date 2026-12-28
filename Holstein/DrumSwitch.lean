module

public import Holstein.DrumPort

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
variable {T : Bool → Glow.Field 2 L → ℝ} {O : Bool → Glow.Field 2 L → ℂ}

theorem stir_observe (p : ∀ b, Ready (poles l) (T b)) (q : ∀ b, Cap (O b) 1)
    (e : l.Nodup) (g : z ∉ l) (f : Blind (layer l) (tariff k J)) (C) :
    ∑ b, observe (T b) (fun y => dipLoss (stir (poles l) T O) y * tariff k J y) C =
    ∑ b, observe (T b) (fun y => dipLoss (O b) y * tariff k J y) C := by
  obtain ⟨j,h⟩ := last_sites g e
  have a := tariff_cont k J
  have u := tariff_fin k J
  refine Eq.trans (sum_congr rfl fun b _ => congrFun (observe_at z (p b).cont
    (loss_times (stir_cap p q).cont a u)) C) ?_
  refine (stir_test p q h f a u C).trans ?_
  exact sum_congr rfl fun b _ => congrFun (observe_at z (p b).cont
    (loss_times (q b).cont a u)).symm C

theorem tariff_blind (j : J ∈ spanOn Aᶜ) (e : layer l ≤ spanOn A) (k : ℝ) :
    Blind (layer l) (tariff k J) := by
  intro x F g
  have t : inner ℝ J F = 0 := by rw [real_inner_comm,off_inner (e g) j]
  rw [tariff,tariff,inner_add_right,t,add_zero]

variable (a₁ : Patch A l F G U) (p₁ : Globe.Reserve I k m₁ Q B w₁ U) (i₁ : flat univ ≤ I)
    (e₁ : Elastic U k u) (y₁ : 0 ≤ u)

include a₁ p₁ i₁ e₁ y₁

theorem local_ready (b : Bool) : Ready (poles l) (offer k F G U b) := by
  have m : 0 ≤ k := by linarith only [p₁.err,p₁.allowance,p₁.strong]
  exact prepare (Lip.drift_of (I:=⊤) (U:=U) (R:=u) (k:=k) e₁ m
    (Globe.turn F b) (Globe.turn G b)) (by positivity) (a₁.ready p₁ i₁ b)

theorem switch (d : δ ∈ flat univ) (q : Cap h 1) (j : J ∈ spanOn Aᶜ)
    (C D : Glow.Field 2 L) :
    port k (settle l k F G U) D (fuse l k F G δ D U h) C J =
      ∑ b, port k U D h (C+Globe.turn (F+δ) b) (J+Globe.turn G b) := by
  have r := local_ready a₁ p₁ i₁ e₁ y₁
  have f := tariff_blind j a₁.sub k
  have t := q.signed D C F δ
  have b : Blind (layer l) (fun y => dipLoss (stir (poles l) (offer k F G U)
      (signed D C F δ h)) y * tariff k J y) := by
    intro x z g
    simp only [dipLoss,stir_slide r _ g,f _ _ g]
  obtain ⟨z,v⟩ := a₁.miss
  rw [port,phased_fuse,a₁.integral p₁ i₁ e₁ y₁
    (loss_times (stir_cap r t).cont (tariff_cont ..) (tariff_fin k J)) b
    (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tariff_fin k J _))]
  refine (stir_observe r t a₁.nd v f C).trans (sum_congr rfl fun u _ => ?_)
  exact (port_turn k U D C h d j a₁.f a₁.g u).symm

end Drum
end HH
