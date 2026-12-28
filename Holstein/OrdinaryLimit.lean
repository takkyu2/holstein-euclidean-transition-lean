module

public import Holstein.Timed

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X] {w : Edge X → ℝ}
    {D h b u : ℝ}

variable [Nonempty X] {q : List (Plan X)}

theorem leading_error (hw : Budget w D) (h : ℝ) (a : ∀ y ∈ q, Sound y) :
    Tendsto (fun p : ℝ × ℕ =>
      dist (approximate w p.1 (p.1^2*h) (q.map (realize p.1)) p.2) (leading w h q p.2))
        joint (𝓝 0) := by
  have z := close_product (I:=fun p : ℝ × ℕ => Basis X p.2)
    (fun p x => letter w p.1 (p.1^2*h) p.2 (realize p.1 x))
    (fun p => term w h p.2) q (fun x hx => inserted hw h (a x hx))
  simpa only [approximate,leading,List.map_map,Function.comp_def] using z.tends

theorem first_limit (hw : Budget w D) (h : ℝ) (a : ∀ y ∈ q, Sound y) (l : q ≠ []) :
    Tendsto (leading w h q) atTop (𝓝 (projectedTrace w h q)) ∧
      Tendsto (fun t => result w t h q) (𝓝[>] 0) (𝓝 (projectedTrace w h q)) := by
  refine comparison_limit (v:=fun t => approximate w t (t^2*h) (q.map (realize t))) ?_
    (leading_error hw h a)
  filter_upwards [simultaneous a] with t g
  exact convergence hw t (t^2*h) g (by simpa using l)

theorem joint_to_full (hw : Budget w D) (h : ℝ) (hb : 0 < b) :
    Tendsto (fun t : ℝ => partition w t (t^2*h) (b/t^2)) (𝓝[>] 0)
      (𝓝 (Z (Flow.spin w h) (frame (Flow.spin w h)) b)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have r := (Metric.tendsto_nhds.mp (Z_limit hw h hb) _ (half_pos hε)).curry
  filter_upwards [eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)),r] with t ht e
  have p : 0 < b/t^2 := div_pos hb (sq_pos_of_pos ht)
  refine lt_of_le_of_lt (le_of_tendsto
    ((positive_limit hw p t (t^2*h)).dist tendsto_const_nhds) ?_) (half_lt_self hε)
  exact e.mono fun _ z => z.le

theorem normalized_limit (hw : Budget w D) (h : ℝ) (hb : 0 < b)
    (a : ∀ y ∈ q, Sound y) (l : q ≠ []) :
    Tendsto (fun t => result w t h q / ((partition w t (t^2*h) (b/t^2)):ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (projectedTrace w h q /
        ((Z (Flow.spin w h) (frame (Flow.spin w h)) b):ℂ))) := by
  exact (first_limit hw h a l).2.div (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (joint_to_full hw h hb)) (Complex.ofReal_ne_zero.mpr (Z_pos ..).ne')

end Word
end HH
