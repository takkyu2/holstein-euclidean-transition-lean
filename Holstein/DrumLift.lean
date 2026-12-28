module

public import Holstein.DrumFold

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
variable {Φ : Token 2 L → Glow.Field 2 L} {p₀ : List (Token 2 L)}
    {T : Finset (Finset (Roads 2 L))} {W : Glow.Field 2 L → ℝ}
    {q : Loop.Tile 2 L ℤ} {s₀ : Flip.Sample 2 L}
    {V₀ : Finset (Sites 2 L) → Glow.Field 2 L → ℝ}
open Flip (Tracks piece residue bundle act orbit)

def spun (Φ : Token 2 L → Glow.Field 2 L) (k : ℝ) (U : Glow.Field 2 L → ℝ)
    (D : Glow.Field 2 L) (p : List (Token 2 L)) (C J : Glow.Field 2 L) :=
  ∑' ω : Fin 2 → ℤ, fan Φ k U D (fun _ => 1) p (C+seam L ω) J

theorem spun_cons (Φ : Token 2 L → Glow.Field 2 L) (k : ℝ) (U : Glow.Field 2 L → ℝ)
    (D : Glow.Field 2 L) (a : Token 2 L) (p : List (Token 2 L)) (C J : Glow.Field 2 L) :
    spun Φ k U D (a::p) C J =
      ∑ b, spun Φ k U D p (C+Globe.turn (a.move+Φ a) b) (J+Globe.turn a.wet b) := by
  simp only [spun,fan,Fintype.sum_bool,tsum_add,add_right_comm C (seam _ _)]

def Lifts (D : Glow.Field 2 L) (Φ : Token 2 L → Glow.Field 2 L)
    (W : Flip.Pack 2 L) (p : List (Token 2 L)) :=
  ∀ a ∈ p, Tracks (Wave.defect D) (a.move+Φ a) a.wet (piece a.core W)

theorem spin_orbit (d : reads x y D) (a : Plan k Y p)
    (r : Lifts D Φ (bundle G s₀) p) (t : Tracks (Wave.defect D) C J (residue (bundle G s₀) p))
    (U : Glow.Field 2 L → ℝ) :
    orbit act (p.map Token.core) (Flip.atom k U G (Wave.defect D) 0) s₀ = spun Φ k U D p C J := by
  induction p generalizing s₀ C J with
  | nil =>
    simp only [residue,cores,Flip.piece_empty,sub_zero] at t
    rw [List.map_nil,orbit,Flip.atom,t.2]
    refine (Rail.mass_repr t.1 (Rail.periodic_angle d) k U 0 (bundle G s₀).2).trans ?_
    unfold Rail.fiber spun
    exact tsum_congr fun _ => (port_one ..).symm
  | cons α p ih =>
    have v := r _ List.mem_cons_self
    have u : Lifts D Φ (bundle G s₀) p := fun _ i => r _ (List.mem_cons_of_mem _ i)
    have w : Lifts D Φ (bundle G (act α.core s₀)) p := by
      intro c i
      have b : c.core ⊆ cores ∅ p := fun x e => in_cores.mpr (Or.inr ⟨c,i,e⟩)
      rw [Flip.piece_act ((Flip.split_null a).mono_right b)]
      exact u c i
    have m := t.add v
    rw [← Flip.residue_left a] at m
    have n := t.sub v
    rw [← Flip.residue_right a] at n
    rw [List.map_cons,orbit,ih a.tail u m,ih a.tail w n,spun_cons,Fintype.sum_bool]
    simp only [Globe.turn,Bool.cond_true,Bool.cond_false,← sub_eq_add_neg]
    exact add_comm _ _

theorem wall_eq (s : ∀ C, port k V (pitch 0 x y) (H x y) C 0 =
        fan Φ k U (pitch 0 x y) (fun _ => 1) p C 0) :
    wall V H 0 x y = spun Φ k U (pitch 0 x y) p 0 0 := by
  unfold wall spun
  refine tsum_congr fun ω => ?_
  rw [zero_add,← s,port_nil]
  have e : batch (reset H (seam L ω)) 0 x y = phased (pitch 0 x y) (seam L ω) (H x y) := by
    funext F
    simp only [batch,reset,phased,sub_eq_add_neg,signal_add,mul_assoc]
  rw [e];rfl

theorem vault_eq (s : ∀ C, observe V 1 C = stream k U 1 0 p C 0) :
    vault V = Rail.allWind k U 1 0 p 0 0 := by
  unfold vault Rail.allWind
  refine tsum_congr fun ω => ?_
  rw [zero_add];exact s _

end Drum
end HH
