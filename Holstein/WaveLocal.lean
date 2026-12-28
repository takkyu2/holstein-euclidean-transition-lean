module

public import Holstein.WaveSuccessive

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j : List E}

omit [FiniteDimensional ℝ E] in
theorem echo (p : allowed l U) (q : allowed l V)
    (a : ∀ y ∈ space l, rect U x v y = 0)
    (e : ∀ y ∈ space l, V (x+y+v)-U (x+y+v) = V (x+y)-U (x+y)) :
    reduce l V (x+v) - reduce l U (x+v) = reduce l V x - reduce l U x := by
  have g (z : E) (h : z ∈ space l) : U (x+z+v)-U (x+z)-(U (x+v)-U x) = 0 := by
    rw [← rect,rect_sym]
    exact a z h
  have j := oscillation (x:=x) (v:=v) (a:=U (x+v)-U x) (b:=0) p
    (fun z h => by rw [g z h,abs_zero])
  have k := oscillation (x:=x) (v:=v) (a:=U (x+v)-U x) (b:=0) q
    (fun z h => abs_nonpos_iff.mpr (by linarith only [g z h,e z h]))
  linarith only [abs_nonpos_iff.mp j,abs_nonpos_iff.mp k]

theorem silent (p : allowed l U) (q : allowed l V) (k : ℝ)
    (a : ∀ y ∈ space l, rect U x v y = 0)
    (e : ∀ y ∈ space l, V (x+y+v)-U (x+y+v) = V (x+y)-U (x+y)) :
    fill l k V (x+v) - fill l k U (x+v) = fill l k V x - fill l k U x := by
  unfold fill
  linarith only [echo p q a e]

omit [FiniteDimensional ℝ E] in
theorem Profile.restrict (p : Profile I k m P U) (g : J ≤ I) :
    Profile J k m P U :=
  ⟨⟨p.valid.nn,p.valid.scales,fun x v h => p.valid.same x v (g h)⟩,
    p.strong,p.err,p.lines,p.lo,p.hi⟩

theorem profile_fill (g : space (l++j) ≤ I) (b : basis (l++j)) (p : Profile I k m P U) :
    allowed (project l j) (fill j k U) := by
  have h := p.fill_close ((other_end _ _).trans g) (extend_basis b)
  exact ((h.rigid ((project_le l j).trans g)).law le_rfl (cut_basis b)).1

end Wave
end HH
