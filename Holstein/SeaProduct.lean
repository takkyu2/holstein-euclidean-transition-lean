module

public import Holstein.SeaCube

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
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}

def row (φ : Roads d L → ℝ → ℝ≥0∞) (r : List (Roads d L)) (F : Glow.Field d L) (i : Roads d L) :=
  if i ∈ r then ∫⁻ t in Arc.band, φ i t else φ i (F i)

section
omit [NeZero L]

theorem integrate_row {φ : Roads d L → ℝ → ℝ≥0∞} (m : ∀ i, Measurable (φ i))
    (p : r.Nodup) (h : unused r F) :
    circle (r.map stick) (fun G => ∏ i, φ i (G i)) F = ∏ i, row φ r F i := by
  induction r generalizing F with
  | nil => simp [circle,row]
  | cons i r ih =>
    obtain ⟨a,t⟩ := List.nodup_cons.mp p
    have e (y : ℝ) :
        (∏ j, row φ r (F+y • stick i) j) =
          φ i y * ∏ j ∈ univ.erase i, row φ (i::r) F j := by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      have v : row φ r (F+y • stick i) i = φ i y := by
        rw [row,ite_eq_right a,adjust_same (h _ List.mem_cons_self)]
      rw [v]
      refine congrArg (φ i y * ·) (prod_congr rfl fun j z => ?_)
      have w := (mem_erase.mp z).1
      simp [row,adjust_other w,w]
    simp only [List.map_cons,circle]
    simp_rw [fun y => ih t (h.next a y),e]
    rw [lintegral_mul_const _ (m i),← mul_prod_erase _ (row φ (i::r) F) (mem_univ i)]
    simp [row]

theorem product {φ : Roads d L → ℝ → ℝ≥0∞} (m : ∀ i, Measurable (φ i)) :
    average (fun G => ∏ i, φ i (G i)) = ∏ i, ∫⁻ y in Arc.band, φ i y := by
  unfold average cube
  rw [integrate_row m (nodup_toList _) (fun _ _ => rfl)]
  simp [row]

end

end Sea
end HH
