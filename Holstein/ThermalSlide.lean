module

public import Holstein.ThermalBracket

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro


abbrev Schedule (I : Type) := List (ℝ × Op I)

variable {I : Type} [Fintype I] [DecidableEq I] {H U A : Op I} {β : ℝ} {q : Schedule I}

def evolve (H : Op I) (β : ℝ) (q : Schedule I) :=
  (q.map fun p => kernel H (β*p.1) * p.2).prod
def static (q : Schedule I) : Op I := (q.map Prod.snd).prod
def imageWord (U : Op I) (q : Schedule I) : Slots I :=
  q.map (fun p => (p.1,coord U p.2))

theorem scaled_ray (H U : Op I) (β t : ℝ) :
    ray (levels H U) (β*t:ℝ) = ray (spec H U β) t := by
  rw [ray,ray];congr 1;funext i
  simp only [levels,spec,Complex.ofReal_mul];congr 1;ring

theorem coord_kernel (a : Hᵀ = H) (b : Resolves H U) (β t : ℝ) :
    coord U (kernel H (β*t)) = ray (spec H U β) t := by
  rw [← present_coord,present_kernel a b,scaled_ray]

theorem coord_mul (a : Ortho U) (A B : Op I) :
    coord U (A * B) = coord U A * coord U B := by rw [coord,rot_mul a,cMul];rfl

theorem coord_trace (a : Ortho U) (A : Op I) :
    trace (coord U A) = ((trace A : ℝ) : ℂ) := by rw [← present_coord,present_trace a,cTrace]

theorem coord_id (a : Ortho U) : coord U 1 = 1 := by rw [coord,rot_one a,cIdentity]

theorem coord_unit (a : Ortho U) (b : Bnd A 1) : UnitBound (coord U A) := by
  rw [← present_coord]
  exact present_unit a (qualify b)

theorem coord_evolve (a : Hᵀ = H) (b : Resolves H U) (β : ℝ) (q : Schedule I) :
    coord U (evolve H β q) = product (spec H U β) (imageWord U q) := by
  induction q with
  | nil => simp [evolve,imageWord,product,coord_id b.1]
  | cons x q ih =>
    rw [show evolve H β (x::q) = kernel H (β*x.1) * x.2 * evolve H β q by simp [evolve],
      coord_mul b.1,coord_mul b.1,coord_kernel a b,ih];rfl

theorem coord_static (b : Ortho U) (q : Schedule I) :
    coord U (static q) = pieces (imageWord U q) := by
  induction q with
  | nil => simp [static,imageWord,pieces,coord_id b]
  | cons x q ih =>
    rw [show static (x::q) = x.2 * static q by simp [static],coord_mul b,ih];rfl

def Regular (H : Op I) (C : ℝ) (q : Schedule I) :=
  ∀ x ∈ q, 0 ≤ x.1 ∧ Bnd x.2 1 ∧ Bnd (double H x.2) C

theorem move_all (a : Hᵀ = H) (b : Resolves H U) {C m : ℝ} (hm : 0 ≤ m)
    (p : 0 ≤ β) (d : Regular H C q) (v : (q.map Prod.fst).sum = 1)
    (z : 4 * exp (1+m) * (β*C) ≤ 1) :
    |trace (evolve H β q) - trace (kernel H β * static q)| ≤
      shiftError m q.length * Z H U β := by
  have w : Clean (spec H U β) m (imageWord U q) := by
    intro x hx
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,l,h⟩ := d y j
    exact ⟨u,coord_unit b.1 l,thermal_small b p h z⟩
  have k := shift_word hm w (by simpa [duration,imageWord,Function.comp_def] using v)
  have i := coord_kernel a b β 1
  rw [mul_one,Complex.ofReal_one] at i
  rw [← i,← coord_static b.1,← coord_mul b.1,← coord_evolve a b,coord_trace b.1,
    coord_trace b.1,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,spec_trace] at k
  simpa only [imageWord,List.length_map] using k

end Transport
end HH
