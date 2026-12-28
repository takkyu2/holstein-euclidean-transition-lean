module

public import Holstein.WallPeriodic
public import Holstein.TriBound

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

theorem available (d N L : ℕ) [NeZero N] : ∃ _ : Config d N L, True :=
  ⟨fun _ => (.sc,false,0),trivial⟩

def law (p : Meeting c H x y s) (E : Correction d N L) (u : ℝ) :=
  Wall.boltz ((ensemble p E u).energy univ) (fun _ => True) (available d N L)

theorem has_colors (E : Correction d N L) (u : ℝ) :
    Function.Surjective (ensemble p E u).col := fun a => ⟨(a,false,0),rfl⟩

theorem sparse (m : 2 ≤ d) (b : d ≤ 3) (hc : 1000000 ≤ c)
    (a : Small c E) (h : u ∈ zone (32*c)) :
    (ensemble p E u).Sparse ∅ (c/10) (law p E u) :=
  (ensemble p E u).periodic_sparse rfl m b (has_colors p E u) (control p a h)
    (strong p hc) (by linarith) le_rfl (by linarith [(allowed hc).2]) (available d N L)

theorem agree (m : 2 ≤ d) (b : d ≤ 3) (hc : 1000000 ≤ c)
    (a : Small c E) (h : u ∈ zone (32*c)) (i j : Z8.Box d L) :
    (law p E u).prob (fun z => (z i).1 ≠ (z j).1) ≤ tolerance c :=
  (ensemble p E u).periodic_agree rfl m b (has_colors p E u) (control p a h)
    (strong p hc) (by linarith) le_rfl (by linarith [(allowed hc).2]) (available d N L) i j

end Tri
end HH
