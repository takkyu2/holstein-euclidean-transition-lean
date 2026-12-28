module

public import Holstein.GroveSeed
public import Holstein.WaveCoherence

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Grove

open scoped ENNReal
open Period Z8 Wave Glow Globe
variable {d L r R N : ℕ} {x y z : Sites d L} {i j : Fin d}
    {A B C D : Finset (Roads d L)} {S T : Finset (Finset (Roads d L))}
    {U V : Glow.Field d L → ℝ} {F G H : Glow.Field d L}
    {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
    {l o : List (Sites d L)} {k m δ s t : ℝ}
variable [NeZero L] {M M' : Finset (Sites d L)}
variable {u v w : ℝ} {C₀ : Finset (Roads d L)}
variable {a c : Token d L} {p q : List (Token d L)} {O : Glow.Field d L → ℝ≥0∞}

def axes (d L : ℕ) [NeZero L] := poles (roots (0 : Sites d L))
def totalCost (U : Glow.Field d L → ℝ) := reduce (axes d L) U

theorem axes_good : basis (axes d L) := roots_proper _

theorem axes_space : space (axes d L) = flat univ := entire _

theorem space_joint (S : Finset (Finset (Roads d L))) :
    space (axes d L) ≤ joint S := axes_space.le.trans (joint_le S)

variable {Q : Glow.Field d L → ℝ} (r₀ : Result M p u k P U S Q V)
include r₀

theorem Result.rigid : Stiff (space (axes d L)) (k-k/16) V :=
  r₀.stable.rigid (space_joint _)

theorem Result.ready : allowed (axes d L) V := (r₀.rigid.law le_rfl axes_good).1

theorem Result.volume (X : Glow.Field d L) :
    stream k U 1 X p 0 0 = flux (totalCost V) X := by
  rw [← r₀.eq 1 continuous_const (fun _ => ENNReal.one_ne_top)
    (fun _ _ _ _ _ _ _ => rfl) X 0 0 (Submodule.zero_mem _),drift_zero]
  exact (test_const _ _ _).trans (congrFun (over_flux r₀.ready) _)

theorem Result.view (o : Continuous O) (f : ∀ x, O x ≠ ⊤) (t : ∀ a ∈ p, Quiet a O)
    (X : Glow.Field d L) : stream k U O X p 0 0 = test (axes d L) V O X := by
  rw [← r₀.eq O o f t X 0 0 (Submodule.zero_mem _),drift_zero]
  rfl

theorem Result.same (H : Glow.Field d L) (X : Glow.Field d L) :
    stream k U 1 X p H 0 = flux (totalCost V) (X+H) := by
  rw [← r₀.eq 1 continuous_const (fun _ => ENNReal.one_ne_top)
    (fun _ _ _ _ _ _ _ => rfl) X H 0 (Submodule.zero_mem _)]
  have j : drift k H 0 V = Wave.shift H V := by ext z;simp [drift,Wave.shift,Wave.base]
  rw [j,observe,test_const]
  refine Eq.trans (over_orbit (B:=flux V) (y:=X+H) fun z _ => ?_)
    (congrFun (over_flux r₀.ready) _)
  rw [flux,Wave.shift,add_right_comm];rfl

end Grove
end HH
