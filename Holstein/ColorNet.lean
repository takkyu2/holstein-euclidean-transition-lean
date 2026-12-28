module

public import Holstein.ColorTail
public import Holstein.ShadowPay
public import Holstein.WebJoin
public import Holstein.Diagram

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L] [NeZero N]
variable {E : Correction d N L} {u v : ℝ}
variable (p : Meeting c H x y s)
open scoped Classical
open Gas Web
variable {t r : Z8.Box d L}
variable {q : Config d N L → Wall.Dist (Finset (Z8.Box d L))}
    {f : Z8.Box d L → ℝ} {b : d ≤ 3}

def troubled (w : ℝ) (z : Config d N L) := univ.filter fun i => opposite w (z i).1

def onNet (b : d ≤ 3) (w : ℝ) (i j : Z8.Box d L)
    (x : Config d N L × Finset (Z8.Box d L)) :=
  Reach (grid b L).stars (troubled w x.1 ∪ x.2) i j

def Slow (d L : ℕ) [NeZero L] (f : Z8.Box d L → ℝ) :=
  (∀ i, ∀ k ∈ axes d L, |f i - f (i+k)| ≤ 1) ∧ ∀ i j, f i-f j ≤ L

theorem gentle (b : d ≤ 3) (a : Slow d L f) : Gentle (grid b L) f := by
  intro i j k
  rcases mem_insert.mp k with rfl|z
  · simp
  rcases mem_union.mp z with v|v <;> obtain ⟨t,r,rfl⟩ := mem_image.mp v
  · exact a.1 _ _ r
  rw [abs_sub_comm]
  simpa only [sub_add_cancel] using a.1 (i-t) _ r

theorem network_bound (m : 2 ≤ d) (b : d ≤ 3) (hc : 1000000 ≤ c)
    (a : Small c E) (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c))
    (y : Favor p E u v) (s : 1 ≤ (L:ℝ)*|v-u|)
    (jnt : ∀ x B, (q x).prob (fun D => B ⊆ D) ≤ (3*dust)^B.card)
    (w : Slow d L f) (i j : Z8.Box d L) :
    ((law p E v).extend q).prob (onNet b (v-u) i j) ≤ 2*exp (-(L:ℝ)/4) + exp (f j-f i) := by
  let M := ensemble p E v
  obtain ⟨t,r,l⟩ := M.axis_lane rfl m
  have k := Web.active_reach (plate_sparse p m b hc a h u) fee_nn jnt (gentle b w)
    (M.shadow_pays b l.1 w.1 w.2) (M.shade_margin rfl b t) i j
  have d := selected_tail p m b hc a g h y s l
  rw [← Dist.extend_prob _ q] at d
  refine le_trans (((law p E v).extend q).either_event ?_) (add_le_add d k)
  intro x t₀
  refine or_iff_not_imp_left.mpr fun e => lift_more ?_ t₀
  exact fun _ b => not_not.mp e _ (mem_filter.mp b).2

end Tri
end HH
