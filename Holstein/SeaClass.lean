module

public import Holstein.SeaFiber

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

def layerTerm (k : ℝ) (U : Glow.Field d L → ℝ) (O : Glow.Field d L → ℝ≥0∞)
    (J : Glow.Field d L) (u : Loop.Chain d L ℤ) (D : Glow.Field d L) :=
  O D * flux (drift k (Loop.lift u) J U) D

omit [NeZero L] in
theorem layer_cont (h : Continuous U) (p : Continuous O) (k : ℝ)
    (J : Glow.Field d L) (u : Loop.Chain d L ℤ) :
    Measurable (layerTerm k U O J u) := by
  refine plain_meas ?_ p
  unfold drift;fun_prop

theorem pin_record (a : periodic O) (e : Continuous O) (h : Continuous U)
    (k : ℝ) (J D : Glow.Field d L) (u : Loop.Chain d L ℤ) :
    observe (drift k (Loop.lift u) J U) O D =
      ∑' g : ZeroPins d L, circle (axes d L) (layerTerm k U O J (u+Loop.Gd g.val)) D := by
  have b : (roots (0 : Sites d L)).Nodup := nodup_toList _
  refine Eq.trans (pin_sum b (layer_cont h e k J u) D) (tsum_congr fun g => ?_)
  rw [circle_shift]
  refine congrArg (fun W => circle (axes d L) W D) ?_
  funext F
  rw [field,layerTerm,layerTerm,(a g.val).2,Loop.lift_add,flux,flux,drift,drift,
    add_right_comm F (Loop.lift (Loop.Gd _)),← add_assoc F (Loop.lift u)]

theorem mass_chart (a : periodic O) (e : Continuous O) (h : Continuous U)
    (k : ℝ) (J D : Glow.Field d L) (q : Loop.Tile d L ℤ) :
    massAt k U O D J q =
      ∑' v : ClassOf q, circle (axes d L) (layerTerm k U O J v.val) D := by
  by_cases t : Legal q
  · obtain ⟨u,f⟩ := t
    rw [mass_repr (H:=Loop.lift u) (f ▸ carry_lift O u) a, fiber,
      chart_sum f (fun v => circle (axes d L) (layerTerm k U O J v) D)]
    exact tsum_congr fun w => by rw [← Loop.lift_add,pin_record a e h]
  have : IsEmpty (ClassOf q) := ⟨fun v => t ⟨v.val,v.property⟩⟩
  simp [massAt,t]

end Sea
end HH
