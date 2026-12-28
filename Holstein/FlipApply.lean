module

public import Holstein.FlipScene

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Flip

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L}
    {k : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U : Glow.Field d L → ℝ} {V : Finset (Sites d L) → Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}
variable {C Z : Finset (Sites d L)} {p o : List (Finset (Sites d L))}
    {σ : Roads d L → Bool} {a₀ : Token d L}
variable {s₀ : Sample d L} {f g : Sample d L → ℝ≥0∞}
variable {W W₁ W₂ : Pack d L}
variable (r : Scene b k C G U V)
    (s : Scheme b k s₀.1 (polar G s₀.2) (sites C s₀.1) l Y)

include r in
theorem Scene.family (e : Frame b C s₀.1 p Y) (t : Legal s₀.1) :
    ∃ l, Scheme b k s₀.1 (polar G s₀.2) (sites C s₀.1) l Y ∧ l.map Token.core = p :=
  e.model r.par t (fun i => by rw [polar_abs];exact r.small i)

include s in
theorem legal_piece (i : Bill b (load s₀.1) (l.map Token.core) Y x A) :
    Legal (Loop.trim s₀.1 A) := by
  rcases (s.invoice i).2.2.2.2 with ⟨_,p,_⟩|rfl
  · obtain ⟨a,t,rfl⟩ := List.mem_map.mp p
    obtain ⟨u,_,e,_⟩ := (s.parts _ t).lift
    exact ⟨u,e⟩
  exact s.left

include r s

theorem start_seed : Seed (regions Y l) (unit b) k U :=
  r.start _ _ s.plan (by rw [s.all];exact subset_union_left)

theorem prepared : Rail.Ready b k (unit b) U l Y :=
  ready s r.par le_rfl (start_seed r s)

theorem removal (i : Bill b (load s₀.1) (l.map Token.core) Y x A) :
    Removal b k (unit b) s₀.1 (polar G s₀.2) (sites C s₀.1) l Y U (V A)
      x A (coreField A G s₀.2) (count C A) :=
  ⟨r.par,le_rfl,s,i,r.after _ _ _ (s.detached i)
    (by rw [detached_cover s i];exact subset_union_left),
    mask_on _ _,r.flaw _ _,count_bound (s.invoice i).2.1,core_norm r.par.max r.held r.small _ _⟩

theorem whole (t : Carries 1 H (Loop.trim s₀.1 Y)) (D : Glow.Field d L) :
    orbit act (l.map Token.core) (atom k U G 1 D) s₀ =
      allWind k U 1 D l H (coreField Y G s₀.2) := by
  refine integral (periodic_one _ _) s.plan (fits_plain s) ?_ _ _
  rw [remaining s.plan (by rw [s.all];exact fix_bundle G _ _ r.held)]
  exact ⟨t,rfl⟩

end Flip
end HH
