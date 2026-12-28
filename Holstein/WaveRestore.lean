module

public import Holstein.WavePearl
public import Holstein.WaveOrbit

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}

theorem Profile.restore_of (p : Profile I k m P U) (g : space l ≤ I) (b : basis l) :
    Profile I k m P (restore l k U) := by
  have j := p.fill_close g b
  refine ⟨j.valid,j.strong,j.err,fun x y => (j.lines x y).sub continuous_const,
    fun v x => ?_,fun v x => ?_⟩
  · rw [restore_chord,← fill_chord];exact j.lo _ _
  rw [restore_chord,← fill_chord];exact j.hi _ _

theorem Elastic.restore_of (e : Elastic U k R) (y : 0 ≤ R) (p : allowed l U) :
    Elastic (restore l k U) k R := by
  intro x v t
  have u := e.fill_of y p x v t
  unfold restore
  convert u using 2
  ring

theorem normalize (p : allowed l (restore l k U)) (h : 0 < k) (b : basis l) :
    reduce l (restore l k U) = reduce l U := by
  funext x
  let y := (space l).starProjection x
  have e : reduce l (base k) y = reduce l (base k) 0 := by
    simpa only [zero_add] using slides (base k) (inside (space l) x) (0:E)
  have t : reduce l (restore l k U) x =
      (reduce l U x - reduce l (base k) 0) + reduce l (base k) y := by
    refine reduce_delta p ((base_stiff h).law le_top b).1 ?_
    intro z j
    have a : (space l).starProjection z = z := (sub_eq_zero.mp (cut_zero j)).symm
    rw [restore,fill,slides _ j,map_add,a,base]
    unfold y;ring
  rw [t,e,sub_add_cancel]

end Wave
end HH
