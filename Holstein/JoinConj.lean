module

public import Holstein.JoinLink

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]


def mirror (z : Sew.Tag) : Sew.Tag := ⟨z.color,conj z.tilt,-z.angle,z.pick⟩
def tint (h : Bool) (z : V → Sew.Tag) := if h then mirror ∘ z else z

theorem bar_wave (θ : ℝ) (n : ℤ) : conj (wave θ n) = wave (-θ) n := by
  rw [Marks.reflect_wave,wave,wave]
  push_cast;ring_nf

theorem bar_full (S : Trial ρ₀) (z : Sew.Tag) (i j : Basis (Fin S.m) S.K) :
    conj (Port.full S.m S.K S.D z.color z.tilt z.angle i j) =
      Port.full S.m S.K S.D (mirror z).color (mirror z).tilt (mirror z).angle i j := by
  simp only [Marks.loc_formula,map_mul,Marks.constant,Marks.character,Period.mark,mirror,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,bar_wave,complexify,map_apply,
    Complex.conj_ofReal,map_div₀,map_inv₀,map_neg,map_natCast,← Complex.exp_conj]

omit [DecidableEq V] in
theorem bar_pad (S : Trial ρ₀) (z : V → Sew.Tag) (i j : Space S V) :
    conj (Sew.pad S z i j) = Sew.pad S (mirror ∘ z) i j := by
  simp only [Marks.each,map_prod,Relay.sensor_apply,map_mul,Complex.conj_ofReal,bar_full,
    Function.comp_apply,Sew.Tag.selected,mirror]

omit [Fintype V] [DecidableEq V] in
theorem twice (z : V → Sew.Tag) : mirror ∘ (mirror ∘ z) = z := by
  funext x
  simp [mirror]

omit [DecidableEq V] in
theorem bar_tint (S : Trial ρ₀) (z : V → Sew.Tag) (l : Bool) (i j : Space S V) :
    conj (Sew.pad S (tint l z) i j) = Sew.pad S (tint (!l) z) i j := by
  cases l <;> simp [bar_pad,tint,twice]

end Join
end HH
