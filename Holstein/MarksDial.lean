module

public import Holstein.MarksValue

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]


theorem periodic (R : Trial ρ₀) (a : Color) (θ : ℝ) (u : ℂ) :
    Port.full R.m R.K R.D a u (θ+π+π) = Port.full R.m R.K R.D a u θ := by
  have d (n : ℤ) : wave (θ+π+π) n = wave θ n := by
    rw [plus,plus,mul_assoc,full_turn,mul_one]
  simp only [Port.full,filterOp,d]

theorem half_turn (R : Trial ρ₀) (D : Book ρ₀) (x : Tri.Spin N) (u : ℂ) :
    let f := styleU D u (Tri.turn N x)
    let g := rotate π (styleU D u x)
    Port.full R.m R.K R.D f.color f.tilt f.angle =
      Port.full R.m R.K R.D g.color g.tilt g.angle := by
  rcases x with ⟨a,b,j⟩
  cases b <;> simp [styleU,style,Tri.turn,Tri.arg,rotate,periodic]

def graph (R : Trial ρ₀) (g : E → V × V) (x : V → Tri.Spin N) (u : ℂ) :=
  Sew.read R g (styleU R.D u ∘ x)

theorem graph_turn (R : Trial ρ₀) (g : E → V × V) (x : V → Tri.Spin N) (u : ℂ) :
    graph R g (Tri.turn N ∘ x) u = graph R g x u := by
  unfold graph
  rw [← phase_lock R g (styleU R.D u ∘ x) π]
  rw [read_eq,read_eq]
  simp only [each,Function.comp_apply,half_turn R R.D]
  rfl

theorem graph_real (R : Trial ρ₀) (g : E → V × V) (x : V → Tri.Spin N) (u : ℝ) :
    conj (graph R g x u) = graph R g x u :=
  real R g _ (u:=u / slope R.D) fun i => by simp [styleU,style]

theorem entire (R : Trial ρ₀) (g : E → V × V) (x : V → Tri.Spin N) :
    Differentiable ℂ (graph R g x) := by
  unfold graph
  simp only [read_eq,each,Function.comp_apply,styleU,style,Tag.selected,decode,sensor_none,loc_formula,constant,character]
  fun_prop

end Marks
end HH
