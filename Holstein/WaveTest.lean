module

public import Holstein.WaveRestore

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

def test (l : List E) (U : E → ℝ) (A : E → ℝ≥0∞) :=
  over l (fun x => A x*flux U x)

def Blind (I : Submodule ℝ E) (A : E → ℝ≥0∞) :=
  ∀ x v, v ∈ I → A (x+v) = A x

theorem plain_meas {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {A : E → ℝ≥0∞} (c : Continuous U) (t : Continuous A) :
    Measurable (fun x => A x*flux U x) :=
  t.measurable.mul c.neg.rexp.measurable.ennreal_ofReal

omit [FiniteDimensional ℝ E] in
theorem test_perm (h : l.Perm j) (c : Continuous U) (t : Continuous A) :
    test l U A = test j U A := by
  let _ := borel E
  have : BorelSpace E := ⟨rfl⟩
  exact over_perm h (plain_meas c t)

omit [FiniteDimensional ℝ E] in
theorem test_blind (p : allowed l U) (c : Blind (space l) A) (t : ∀ x, A x ≠ ⊤) (x : E) :
    test l U A x = A x * flux (reduce l U) x := by
  rw [← over_flux p]
  exact over_factor (t x) fun z v => by rw [c x z v]

theorem restore_test (p : Profile I k m P U) (e : Elastic U k R) (y : 0 ≤ R)
    (h : l.Perm (j++o)) (a : space o ≤ I) (b : basis o) (s : Continuous A)
    (c : Blind (space o) A) (t : ∀ x, A x ≠ ⊤) :
    test l (restore o k U) A = test l U A := by
  have u := ((p.rigid a).law le_rfl b).1
  have v := (((p.restore_of a b).rigid a).law le_rfl b).1
  rw [test_perm h (e.restore_of y u).cont s,test_perm h e.cont s]
  unfold test
  rw [over_cat,over_cat]
  congr 1
  funext x
  exact (test_blind v c t x).trans ((congrArg (fun f : E → ℝ => A x*flux f x)
    (normalize v (by linarith only [p.strong,p.err]) b)).trans (test_blind u c t x).symm)

end Wave
end HH
