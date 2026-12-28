module

public import Holstein.DrumLocal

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

theorem Quiet.mul {g : Glow.Field 2 L → ℂ} (u : Quiet A h) (v : Quiet A g) :
    Quiet A (fun w => h w*g w) :=
  fun F t p w => by simp only [u F t p w,v F t p w]

theorem sample_quiet {ι : Type} [Fintype ι] {T : ι → Glow.Field 2 L → ℂ}
    (g : ∀ i, Quiet A (T i)) : Quiet A (sample T) :=
  fun F t p w => by simp only [sample,fun i => g i F t p w]

theorem Quiet.after (u : Quiet A h) (e : Separates A U) (g : layer j ≤ spanOn A)
    (p : Ready (poles j) U) (c : Continuous h) :
    Quiet A (avg (poles j) U h) := by
  intro F d b x
  have v (z : Glow.Field 2 L) (t : z ∈ space (poles j)) :
      U (x+F+z) = (U (x+F)-U x)+U (x+z) := by
    have i := e x F (off_iff.mpr b) z (g t)
    unfold rect at i;linarith only [i]
  have r := reduce_delta p.good p.good v
  rw [p.expand c,p.expand c]
  apply integral_congr_ae
  filter_upwards [support (poles j)] with z t
  rw [pdf,pdf,r,v z t,add_sub_add_left_eq_sub,add_right_comm x F z,u F d b]

def Packed (p : List (Token 2 L)) (S : Finset (Finset (Roads 2 L))) :=
  ∀ A ∈ S, ∃ a ∈ p, A ⊆ box a.z (patch a.n)

theorem Clear.touch (t : Clear p n x) (g : α ∈ p) (a : A ⊆ box α.z (patch α.n))
    {e : Roads 2 L} (d : e ∈ A) (h : r ≤ 64*outer n)
    (i : sep e.1 x ≤ r) : A ⊆ box x (r+2*outer n) := by
  have j : sep e.1 α.z ≤ patch α.n := (mem_filter.mp (a d)).2
  have v := Loop.triangle x e.1 α.z
  rw [Loop.reverse x e.1] at v
  have m : patch α.n < outer n := lt_of_not_ge (fun u => by have := t α g u;omega)
  intro f w
  have k := (mem_filter.mp (a w)).2
  have y := Loop.triangle f.1 α.z e.1
  rw [Loop.reverse α.z e.1] at y
  exact mem_filter.mpr ⟨mem_univ _,(Loop.triangle f.1 e.1 x).trans (by omega)⟩

theorem Packed.sub (t : Packed p S) (u : Clear p n x) (v : Clear p n y)
    (h : r ≤ 64*outer n) :
    close S (pairBox x y r) ⊆ pairBox x y (r+2*outer n) := by
  intro e w
  rcases close_mem.mp w with d|⟨A,d,b,g⟩
  · exact pair_up _ _ (by omega) d
  obtain ⟨a,i,m⟩ := t A d
  obtain ⟨f,j,k⟩ := not_disjoint_iff.mp b
  rcases pair_in.mp k with z|z
  · exact mem_union_left _ (u.touch i m j h z g)
  exact mem_union_right _ (v.touch i m j h z g)

structure Normal (n : ℕ) (x y : Sites 2 L) (h : Glow.Field 2 L → ℂ) : Prop where
  cap : Cap h 1
  sym : Mirror h
  localize : Quiet (pairBox x y (16*outer n)) h

theorem normal_one (n : ℕ) (x y : Sites 2 L) : Normal n x y (fun _ => 1) :=
  ⟨⟨continuous_const,fun _ => norm_one.le⟩,fun _ => (map_one _).symm,fun _ _ _ _ => rfl⟩

end Drum
end HH
