module

public import Holstein.DrumScene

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

def points (x y : Sites 2 L) : Finset (Roads 2 L) := {(x,0),(y,0)}

structure Insertion (S : Finset (Finset (Roads 2 L))) (x y : Sites 2 L)
    (h : Glow.Field 2 L → ℂ) : Prop where
  cap : Cap h 1
  sym : Mirror h
  support : ∀ A, Clean S A → points x y ⊆ A → Quiet A h
  free : (∀ A ∈ S, Disjoint A (points x y)) → h = fun _ => 1

def Bundle (S : Finset (Finset (Roads 2 L)))
    (H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ) :=
  ∀ x y, Insertion S x y (H x y)

theorem Insertion.one (x y : Sites 2 L) : Insertion ∅ x y (fun _ => 1) :=
  ⟨⟨continuous_const,fun _ => norm_one.le⟩,fun _ => (map_one _).symm,
    fun _ _ _ _ _ _ _ => rfl,fun _ => rfl⟩

theorem Packed.free (r : Packed p S) (u : Clear p 0 x) (v : Clear p 0 y)
    (i : Insertion S x y h) : h = fun _ => 1 := by
  refine i.free fun A t => ?_
  obtain ⟨a,m,g⟩ := r A t
  have d : outer 0 ≤ patch a.n := patch_pos _
  have x₀ := u a m d
  have y₀ := v a m d
  rw [disjoint_left]
  intro e j z
  have w : sep e.1 a.z ≤ patch a.n := (mem_filter.mp (g j)).2
  simp only [points,mem_insert,mem_singleton] at z
  rcases z with rfl|rfl <;> simp only at w <;> omega

theorem Scene.local_input (s : Scene p S k Q U) (u : Clear p n x) (w : Clear p n y)
    (a : Z8.sep v 0 ≤ 2*outer n) (i : Insertion S (x+v) (y+v) h) :
    Quiet (pairBox x y (12*outer n)) h := by
  have t : points (x+v) (y+v) ⊆ pairBox x y (2*outer n) := by
    intro e g
    simp only [points,mem_insert,mem_singleton] at g
    rcases g with rfl|rfl
    · exact pair_in.mpr (Or.inl (by rw [offset];exact a))
    exact pair_in.mpr (Or.inr (by rw [offset];exact a))
  exact (i.support _ (s.tree.clean _) (t.trans (within S _))).up
    ((s.pack.sub u w (by omega)).trans (pair_up _ _ (by omega)))

def batch (H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ) :
    ℕ → Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ
  | 0,x,y => fun G => signal (pitch 0 x y) G * H x y G
  | n+1,x,y => sample fun u : Shifts L (n+1) => batch H n (x+u.val) (y+u.val)

def unhook (H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ) (n : ℕ)
    (x y : Sites 2 L) (G : Glow.Field 2 L) :=
  signal (-(pitch n x y)) G * batch H n x y G

def nodeAvg (U : Glow.Field 2 L → ℝ) (H : Sites 2 L → Sites 2 L → Glow.Field 2 L → ℂ)
    (n : ℕ) (x y : Sites 2 L) := avg (poles (band n x y)) U (unhook H n x y)

theorem Bundle.cap (q : Bundle S H) (n : ℕ) (x y : Sites 2 L) :
    Cap (batch H n x y) 1 := by
  induction n generalizing x y with
  | zero => exact (q x y).cap.twist _
  | succ n ih => rw [batch];exact sample_cap fun _ => ih _ _

theorem Bundle.mirror (q : Bundle S H) (n : ℕ) (x y : Sites 2 L) :
    Mirror (batch H n x y) := by
  induction n generalizing x y with
  | zero => exact (mirror_signal _).mul (q x y).sym
  | succ n ih => rw [batch];exact sample_mirror fun _ => ih _ _

end Drum
end HH
