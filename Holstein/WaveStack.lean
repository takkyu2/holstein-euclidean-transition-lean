module

public import Holstein.WaveRegular

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {U V : E → ℝ} {d v w x : E} {a b : ℝ}
variable {W : E → ℝ} {l : List E}

def space : List E → Submodule ℝ E
  | [] => ⊥
  | u::s => Submodule.span ℝ {u} ⊔ space s

def basis : List E → Prop
  | [] => True
  | u::s => u ∉ space s ∧ basis s

theorem space_iff : x ∈ space (d::l) ↔ ∃ t : ℝ, ∃ z ∈ space l, t • d + z = x := by
  rw [space,Submodule.mem_sup]
  constructor
  · rintro ⟨_,y,z,u,e⟩
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp y
    exact ⟨t,z,u,e⟩
  rintro ⟨t,z,u,e⟩
  exact ⟨_,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,z,u,e⟩

theorem tail (d : E) (l : List E) : space l ≤ space (d::l) := by rw [space];exact le_sup_right

theorem head (d : E) (l : List E) : d ∈ space (d::l) :=
  space_iff.mpr ⟨1,0,(space l).zero_mem,by simp⟩

def reduce : List E → (E → ℝ) → E → ℝ
  | [], U => U
  | d::l, U => Sweep d (reduce l U)

def allowed : List E → (E → ℝ) → Prop
  | [], _ => True
  | d::l, U => Good d (reduce l U) ∧ allowed l U

theorem slides (U : E → ℝ) (m : v ∈ space l) (x) :
    reduce l U (x+v) = reduce l U x := by
  induction l generalizing v x with
  | nil =>
    rw [space,Submodule.mem_bot] at m
    rw [m,add_zero]
  | cons d l ih =>
    obtain ⟨t,z,p,rfl⟩ := space_iff.mp m
    rw [add_comm (t • d),← add_assoc,reduce,slide]
    have e : line (reduce l U) (x+z) d = line (reduce l U) x d := by
      ext y
      rw [line,add_right_comm,ih p];rfl
    rw [Sweep,e];rfl

theorem line_move (U : E → ℝ) (x d v : E) (t : ℝ) :
    line U (x+v) d t = line U (x+t • d) v 1 := by simp [line,add_right_comm x v]

end Wave
end HH
