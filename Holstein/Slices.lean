module

public import Holstein.KernelLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {t μ D β : ℝ} {w : Edge X → ℝ} {U : Op (Basis X K)}

abbrev Event (X : Type) := Interval (Infinity X)

def slice (k : ℕ) (y : Event X) : Interval (Basis X k) :=
  (y.1,y.2.1,y.2.2.submatrix number number)

def Regular (q : List (Event X)) :=
  ∀ y ∈ q, 0 < y.1 ∧ ∀ k, UnitBound (slice k y).2.2

def insertion (k : ℕ) (y : Event X) := localOp oddSector (slice k y)

def letter (w : Edge X → ℝ) (t μ : ℝ) (k : ℕ) (y : Event X) :=
  complexify (kernel (ham k w t μ) y.1) * insertion k y

def approximate (w : Edge X → ℝ) (t μ : ℝ) (q : List (Event X)) (k : ℕ) :=
  trace (q.map (letter w t μ k)).prod

theorem sliced (q : List (Event X)) (k : ℕ) (h : Regular q) :
    Legal (q.map (slice k)) ∧ lengthSum (q.map (slice k)) = lengthSum q ∧
    bill (q.map (slice k)) = bill q := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨(h y hy).1.le,(h y hy).2 k⟩
  · simp [lengthSum,Function.comp_def,slice]
  · simp only [bill,List.map_map]; rfl

theorem identify (w : Edge X → ℝ) (t μ : ℝ) (q : List (Event X)) (k : ℕ) :
    approximate w t μ q k = value (ham k w t μ) oddSector 1 (q.map (slice k)) := by
  rw [approximate,value,one_mul,steps,List.map_map]
  rfl

theorem restrict_insert {k l : ℕ} (h : k ≤ l) (y : Event X) :
    (insertion l y).submatrix (grow h) (grow h) = insertion k y := by
  ext i j
  simp only [submatrix_apply,insertion,localOp,select,diagonal_mul]
  rfl

def aligned (w : Edge X → ℝ) (t μ : ℝ) {k l : ℕ} (h : k ≤ l) (y : Event X) :=
  complexify (pad (grow h) (kernel (ham k w t μ) y.1)) * insertion l y

theorem align_trace (w : Edge X → ℝ) (t μ : ℝ) {k l : ℕ} (h : k ≤ l) (q : List (Event X))
    (u : q ≠ []) :
    trace (q.map (aligned w t μ h)).prod = approximate w t μ q k := by
  have a := restrict_trace (grow_inj h) (fun y : Event X => kernel (ham k w t μ) y.1)
    (insertion l) q u
  simp only [restrict_insert] at a
  exact a

end Word
end HH
