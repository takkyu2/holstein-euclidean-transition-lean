module

public import Holstein.RailGauge

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}

def Carries (O : Glow.Field d L → ℝ≥0∞) (H : Glow.Field d L) (q : Loop.Tile d L ℤ) :=
  ∃ u : Loop.Chain d L ℤ, Loop.C u = q ∧ H - Loop.lift u ∈ silent O

theorem carry_lift (O : Glow.Field d L → ℝ≥0∞) (u : Loop.Chain d L ℤ) :
    Carries O (Loop.lift u) (Loop.C u) :=
  ⟨u,rfl,by rw [sub_self];exact (silent O).zero_mem⟩

theorem carry_zero (O : Glow.Field d L → ℝ≥0∞) : Carries O 0 0 := by
  have e : Loop.C (0 : Loop.Chain d L ℤ) = 0 := by
    funext i j x
    simp [Loop.C,Loop.D]
  have h : Loop.lift (0 : Loop.Chain d L ℤ) = 0 := by
    ext ⟨x,i⟩;simp [Loop.lift_val]
  simpa only [e,h] using carry_lift O (0 : Loop.Chain d L ℤ)

variable {q' : Loop.Tile d L ℤ}

theorem Carries.add (h : Carries O H q) (t : Carries O G q') :
    Carries O (H+G) (q+q') := by
  obtain ⟨u,rfl,v⟩ := h
  obtain ⟨w,rfl,b⟩ := t
  refine ⟨u+w,Loop.C_add ..,?_⟩
  rw [Loop.lift_add,add_sub_add_comm]
  exact (silent O).add_mem v b

theorem Carries.sub (h : Carries O H q) (t : Carries O G q') :
    Carries O (H-G) (q-q') := by
  obtain ⟨u,rfl,v⟩ := h
  obtain ⟨w,rfl,b⟩ := t
  refine ⟨u-w,Loop.C_sub ..,?_⟩
  rw [Loop.lift_sub,sub_sub_sub_comm]
  exact (silent O).sub_mem v b

theorem Carries.encodes (e : Carries O H q) : Loop.encodes H q := by
  obtain ⟨u,rfl,⟨⟨f,m⟩,_⟩⟩ := e
  intro x i k
  have y := flat_curl (F:=H-Loop.lift u) (A:=univ)
    ⟨f,m⟩ i k (mem_univ (x,i)) (mem_univ _) (mem_univ _) (mem_univ _)
  rw [← Loop.lift_curl]
  simp only [Glow.curl,PiLp.sub_apply] at y ⊢
  linarith only [y]

end Rail
end HH
