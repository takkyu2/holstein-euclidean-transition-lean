module

public import Holstein.ShadowTail
public import Holstein.TriTail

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

def minority (w : ℝ) (x : Config d N L) (i : Z8.Box d L) := strain w (x i).1

def limited (p : Meeting c H x y s) (E : Correction d N L)
    (u v : ℝ) (t : Z8.Box d L) (x : Config d N L) :=
  ∀ i, opposite (v-u) (x i).1 → i ∈ (ensemble p E v).shadowed t (minority (v-u) x)

omit [NeZero N] in
theorem minority_edges (E : Correction d N L) (u v : ℝ) (x : Config d N L) :
    (ensemble p E v).bad (minority (v-u) x) ⊆ (ensemble p E v).flaws x := by
  intro e h
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact (ensemble p E v).in_flaws.mpr ⟨a,fun t => b (congrArg (strain (v-u)) t)⟩

theorem plate_sparse (m : 2 ≤ d) (b : d ≤ 3) (hc : 1000000 ≤ c)
    (a : Small c E) (h : v ∈ zone (32*c)) (u : ℝ) :
    Web.Sparse (law p E v) (fun x => (ensemble p E v).plates (minority (v-u) x)) fee :=
  (ensemble p E v).plate_bound (sparse p m b hc a h) (by linarith)
    (minority (v-u)) (minority_edges p E u v)

end Tri
end HH
