module

public import Holstein.KeelFull

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period
variable {ρ₀ : Option Bool} {N : ℕ} [NeZero N] {n : ℤ}
variable (S : Trial ρ₀) [NeZero S.m] (s : 2*(S.m+1) < N)
    {V : Type} [Fintype V] [DecidableEq V]
variable (a : V → Color) (u : ℝ) (f : V → ℝ) (k : V → ℤ) (z : ∀ v, k v ∈ modes 1)
    {E : Type} [Fintype E] (g : E → V × V) (q : E → ℂ)

def tags (a : V → Color) (u : ℝ) (f : V → ℝ) : V → Sew.Tag :=
  fun i => ⟨a i,u,f i,none⟩

def tone (k : V → ℤ) (f : V → ℝ) := ∏ i, character (f i) (k i)

def angles (t : V → Tri.Dial N) : V → ℝ := fun i => Tri.arg (t i)

include s z in
theorem grid (i j : Space S V) :
    (∑ t : V → Tri.Dial N, tone k (f+angles t) * pad S (tags a u (f+angles t)) i j) =
      ∑ t : V → Tri.Dial N, tone k (angles t) * pad S (tags a u (angles t)) i j := by
  let b (v : V) (t : ℝ) := character t (k v) *
    Port.full S.m S.K S.D (a v) u t (Period.split S V i v) (Period.split S V j v)
  let y (v : V) (x : Tri.Dial N) := b v (f v+Tri.arg x)
  let w (v : V) (x : Tri.Dial N) := b v (Tri.arg x)
  have h (l : V → ℝ) : tone k l * pad S (tags a u l) i j = ∏ v, b v (l v) := by
    simp only [tone,b,Marks.each,tags,Sew.Tag.selected,Relay.decode,Relay.sensor_none,prod_mul_distrib]
  simp only [h]
  change (∑ t : V → Tri.Dial N, ∏ v, y v (t v)) = ∑ t : V → Tri.Dial N, ∏ v, w v (t v)
  rw [← Fintype.prod_sum y,← Fintype.prod_sum w]
  exact prod_congr rfl fun v _ => full S s u (f v) (z v) (a v) (Period.split S V i v) (Period.split S V j v)

end Keel
end HH
