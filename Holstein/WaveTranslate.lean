module

public import Holstein.WaveQuad

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}

def shift (v : E) (U : E → ℝ) (x : E) := U (x+v)

omit [InnerProductSpace ℝ E] in
theorem shift_chord (v : E) (U : E → ℝ) (x d) :
    chord (shift v U) x d = chord U (x+v) d := by
  rw [chord,chord,shift,shift,shift,add_right_comm x d,sub_add_eq_add_sub]

theorem shift_line (v : E) (U : E → ℝ) (x d) :
    line (shift v U) x d = line U (x+v) d := by
  funext s;rw [line,line,shift,add_right_comm]

theorem shift_reduce (v : E) (l : List E) (U : E → ℝ) :
    reduce l (shift v U) = shift v (reduce l U) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    funext x
    rw [reduce,ih,Sweep,shift_line,shift,reduce];rfl

theorem Stiff.move (p : Stiff I k U) (w : E) : Stiff I k (shift w U) := by
  refine ⟨fun x d => by rw [shift_line];apply p.regular,p.pos,?_,?_⟩
  · intro v h x;rw [shift_chord];apply p.bond v h
  intro v
  obtain ⟨C,j⟩ := p.margin v
  exact ⟨C,fun s r z h x => by rw [shift_chord];apply j s r z h⟩

theorem Lip.move (p : Lip I U V s) (v : E) : Lip I (shift v U) (shift v V) s := by
  intro x u h
  simp only [shift,add_right_comm x u];exact p _ _ h

end Wave
end HH
