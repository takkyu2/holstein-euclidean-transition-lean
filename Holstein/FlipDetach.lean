module

public import Holstein.FlipClip

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Flip

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}
variable {C Z : Finset (Sites d L)} {p o : List (Finset (Sites d L))}
    {σ : Roads d L → Bool} {a₀ : Token d L}
variable {s₀ : Sample d L} {f g : Sample d L → ℝ≥0∞}
variable {W W₁ W₂ : Pack d L}

omit [NeZero L] in
theorem map_detach (A : Finset (Sites d L)) (l : List (Token d L)) :
    (detach l A).map Token.core = (l.map Token.core).filter fun B => B ≠ A := by
  simp only [List.filter_map,detach,Function.comp_def]

theorem remaining_clip (h : Plan k A l)
    (t : piece (cores A l) (bundle G s₀) = bundle G s₀) :
    residue (bundle (wipe A G) (clip A s₀)) l = 0 := by
  rw [residue,clip_other (cores_split h).1,clip_bundle]
  have y := remaining h t
  unfold residue at y
  rw [← y]
  abel

theorem detached_cover (s : Scheme b k q G X l Y)
    (e : Bill b (load q) (l.map Token.core) Y x A) :
    cores A (detach l A) = X := by
  rcases (s.invoice e).2.2.2.2 with ⟨h,i,_⟩|rfl
  · obtain ⟨a,t,rfl⟩ := List.mem_map.mp i
    rw [← s.all,h]
    ext y
    simp only [in_cores,detach_mem,notMem_empty,false_or]
    constructor
    · rintro (j|⟨c,⟨g,_⟩,v⟩)
      · exact ⟨a,t,j⟩
      exact ⟨c,g,v⟩
    rintro ⟨c,g,v⟩
    by_cases z : c.core = a.core
    · exact Or.inl (z ▸ v)
    exact Or.inr ⟨c,⟨g,z⟩,v⟩
  rw [tail_list s,s.all]

theorem fits_cut (s : Scheme b k s₀.1 (polar G s₀.2) X l Y)
    (h : Bill b (load s₀.1) (l.map Token.core) Y x A) :
    FitsList 1 (bundle (wipe A G) (clip A s₀)) (detach l A) := by
  intro a i
  obtain ⟨r,t⟩ := (s.detached h).member a i
  rw [clip_other (apart r t).symm]
  exact fits_plain s a (detach_mem.mp i).1

end Flip
end HH
