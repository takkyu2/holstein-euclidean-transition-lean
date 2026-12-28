module

public import Holstein.FlipIntegral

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

theorem tracks_plain (h : Matches b k q G a₀) :
    Tracks 1 a₀.move a₀.wet (piece a₀.core (q,G)) := by
  obtain ⟨u,f,v,e,_⟩ := h.lift
  refine ⟨⟨u,v,silent_one ?_⟩,h.wet⟩
  rw [e,show Loop.lift u - grad f - Loop.lift u = -grad f by abel]
  exact (flat univ).neg_mem ⟨_,fun _ _ => rfl⟩

theorem tracks_test (h : Matches b k q G a₀) (e : reads x y F)
    (p : outer a₀.n ≤ sep x a₀.z) (r : outer a₀.n ≤ sep y a₀.z) :
    Tracks (Wave.defect F) a₀.move a₀.wet (piece a₀.core (q,G)) := by
  obtain ⟨u,f,v,t,g⟩ := h.lift
  refine ⟨⟨u,v,?_⟩,h.wet⟩
  rw [t,show Loop.lift u - grad f - Loop.lift u = -grad f by abel]
  exact (Rail.silent _).neg_mem (silent_angle e f ((g x p).trans (g y r).symm))

omit [NeZero L] in
theorem fix_bundle (G : Glow.Field d L) (σ : Roads d L → Bool) (q : Loop.Tile d L ℤ)
    (h : G ∈ spanOn (foot C)) : piece (sites C q) (bundle G (q,σ)) = bundle G (q,σ) := by
  refine Prod.ext (total_trim (q:=q) (X:=sites C q) subset_union_right) ?_
  ext e
  change limitTo (foot (sites C q)) (polar G σ) e = polar G σ e
  by_cases w : e ∈ foot (sites C q)
  · exact val_on w
  have f : e ∉ foot C := fun r => w (mem_product.mpr
    ⟨mem_union_left _ (mem_product.mp r).1,mem_univ _⟩)
  rw [val_off w]
  simp [polar,vec_eval,on_iff.mp h e f]

theorem remaining (h : Plan k A l) (t : piece (cores A l) W = W) :
    residue W l = piece A W := by
  rw [(cores_split h).2,piece_join (cores_split h).1] at t
  exact sub_eq_iff_eq_add.mpr t.symm

theorem fits_plain (s : Scheme b k s₀.1 (polar G s₀.2) X l Y) :
    FitsList 1 (bundle G s₀) l :=
  fun _ i => tracks_plain (s.parts _ i)

end Flip
end HH
