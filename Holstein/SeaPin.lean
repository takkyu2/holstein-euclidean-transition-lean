module

public import Holstein.SeaBand

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sea

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}

abbrev Pins (l : List (Sites d L)) :=
  {f : Sites d L → ℤ // ∀ x ∉ l, f x = 0}

def place (x : Sites d L) (n : ℤ) := fun y => if y=x then n else (0:ℤ)

def insertPin (x : Sites d L) (l : List (Sites d L)) (p : ℤ × Pins l) : Pins (x::l) :=
  ⟨place x p.1 + p.2.val,fun y h => by
    simp only [List.mem_cons,not_or] at h
    simp [place,h.1,p.2.property _ h.2]⟩

section
omit [NeZero L]

theorem insert_bij (e : x ∉ l) : Function.Bijective (insertPin x l) := by
  constructor
  · rintro ⟨n,f⟩ ⟨m,g⟩ t
    have j : place x n + f.val = place x m + g.val := congrArg Subtype.val t
    have h := congrFun j x
    simp [place,f.property _ e,g.property _ e] at h
    subst m
    exact Prod.ext rfl (Subtype.ext (add_left_cancel j))
  intro f
  have h : ∀ y ∉ l, (f.val-place x (f.val x)) y = 0 := by
    intro y t
    by_cases a : y=x
    · simp [a,place]
    simp [place,a,f.property y (by simp [a,t])]
  exact ⟨(f.val x,⟨_,h⟩),Subtype.ext (by
    change place x (f.val x)+(f.val-place x (f.val x)) = f.val
    abel)⟩

theorem pins_empty (d L : ℕ) : ∃! _f : Pins ([] : List (Sites d L)), True := by
  refine ⟨⟨0,fun _ _ => rfl⟩,trivial,fun f _ => Subtype.ext ?_⟩
  funext x;exact f.property _ (by simp)

end

def field (l : List (Sites d L)) (f : Pins l) := Loop.lift (Loop.Gd f.val)

theorem field_insert (x : Sites d L) (l : List (Sites d L)) (n : ℤ) (f : Pins l) :
    field (x::l) (insertPin x l (n,f)) = Arc.step n • pole x + field l f := by
  rw [field,field,Loop.lift_grad,Loop.lift_grad]
  rw [pole,← grad_smul,← grad_add]
  congr 1
  funext y
  by_cases t : y=x <;> simp [insertPin,place,t,Arc.step,add_mul]

end Sea
end HH
