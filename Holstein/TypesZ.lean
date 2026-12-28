module

public import Holstein.CellModel

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell

def Axial (p : ℝ × ℝ) (A B : Spin) :=
  (A = pole p.1 ∧ B = pole p.2) ∨ (A = pole p.2 ∧ B = pole p.1)

def costC (D c : ℝ) (p : ℝ → ℝ × ℝ) (h : ℝ) :=
  freeCell D c h (pole (p h).1) (pole (p h).2)
def costS (D c R h : ℝ) := freeCell D c h (latitude D h R) (latitude D h R)

/-- The three same-cell trace labels, with two opposite CDW orientations.
The costs below are the leading two-hop edge coefficients, before errors. -/
def edgeC (D c z w : ℝ) := 2*c*D*(1-z^2+w^2)
def edgeCS (D c z u : ℝ) := 2*c*D*(1-z*u)
def edgeS (D c u r : ℝ) := 2*c*D*(1-u^2)+2*c*r^2
def costs (D c z w u r : ℝ) :=
  let K := 2*c*r^2
  let P := (edgeC D c z w + edgeS D c u r)/2 - edgeCS D c z u
  K > c/5 ∧ P = c*(D*(w^2-(u-z)^2)+r^2) ∧ 2*K ≤ P ∧
  K ≤ edgeC D c z w - (2*c*D*(1-z^2-w^2))

def CellLaw (D c : ℝ) :=
  ∃ R H : ℝ, ∃ p : ℝ → ℝ × ℝ,
    R ∈ Ioo (1023/1024:ℝ) 1 ∧ R = tanh (c*R) ∧
    H ∈ Ioo (D-1/8) (D-1/32) ∧ H ∈ Ioo (√(D^2-1)) (√(D^2-1)+4/c) ∧
    (∀ h ∈ Icc 0 (D-1/32),
      (p h).1 ∈ Icc (1023/1024:ℝ) 1 ∧ (p h).2 ∈ Icc (-1:ℝ) (-1023/1024) ∧
      (p h).1 = tanh (c*(h-D*(p h).2)) ∧ (p h).2 = tanh (c*(h-D*(p h).1)) ∧
      1/3 < (latitude D h R).2 ∧
      ∀ A B, Minimizes D c h A B ↔
        (h ≤ H ∧ Axial (p h) A B) ∨
        (H ≤ h ∧ A = latitude D h R ∧ B = latitude D h R)) ∧
    let z := ((p H).1+(p H).2)/2
    let w := ((p H).1-(p H).2)/2
    let u := H/(D+1)
    let r := (latitude D H R).2
    costC D c p H = costS D c R H ∧ HasDerivAt (costC D c p) (-2*z) H ∧
    HasDerivAt (costS D c R) (-2*u) H ∧
    z ∈ Icc (0:ℝ) (1/2048) ∧ u-z ∈ Icc (4/5:ℝ) (9/10) ∧ costs D c z w u r

end Cell
end HH
