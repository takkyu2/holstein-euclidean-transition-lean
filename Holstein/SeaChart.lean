module

public import Holstein.SeaPin
public import Holstein.SeaPass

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

theorem field_zero (f : Pins ([] : List (Sites d L))) : field [] f = 0 := by
  have e : f.val = 0 := by funext a;exact f.property _ (by simp)
  ext ⟨x,i⟩
  simp [field,Loop.lift_val,Loop.Gd,Loop.D,e]

theorem pin_sum (h : l.Nodup) (m : Measurable O) (D : Glow.Field d L) :
    over (poles l) O D =
      ∑' f : Pins l, circle (poles l) O (D+field l f) := by
  induction l generalizing D with
  | nil =>
    obtain ⟨f,_,v⟩ := pins_empty d L
    rw [tsum_eq_single f (fun g i => (i (v g trivial)).elim),field_zero,add_zero]
    rfl
  | cons x l ih =>
    let E := Equiv.ofBijective (insertPin x l) (insert_bij (List.nodup_cons.mp h).1)
    have a := (List.nodup_cons.mp h).2
    rw [← E.tsum_eq,tsum_prod']
    simp only [E,Equiv.ofBijective_apply,field_insert,poles,List.map_cons]
    change over (pole x :: poles l) O D =
      ∑' n : ℤ, ∑' f : Pins l, circle (pole x :: poles l) O (D+(Arc.step n • pole x+field l f))
    rw [open_line _ m]
    have t (n : ℤ) (f : Pins l) :
        Measurable (fun u : ℝ => circle (poles l) O
          (D+u • pole x+Arc.step n • pole x+field l f)) :=
      (circle_meas _ m).comp (show Continuous (fun u : ℝ =>
        D+u • pole x+Arc.step n • pole x+field l f) by fun_prop).measurable
    simp_rw [ih a]
    rw [lintegral_tsum (fun n => (Measurable.tsum (t n)).aemeasurable)]
    refine tsum_congr fun n => ?_
    rw [lintegral_tsum (fun f => (t n f).aemeasurable)]
    refine tsum_congr fun f => ?_
    simp only [circle]
    exact lintegral_congr fun _ => by congr 1;abel

end Sea
end HH
