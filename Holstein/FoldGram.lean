module

public import Holstein.FoldStep

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

open Product

variable {P I J W : Type} [Fintype P] [Fintype I] [Fintype J] [Fintype W]

def glued (n : ℕ) (a b : Side P) :=
  trace (twin a.probe b.probe * layer (Product.step n) a b ^ n)

def pairTrace (a b : Side P) :=
  trace (twin a.probe b.probe * NormedSpace.exp (join a b))

theorem transfer (a b : Side P) :
    Tendsto (fun n => glued n a b) atTop (𝓝 (pairTrace a b)) := by
  have c : Continuous (fun x : COp (a.state × b.state) => trace (twin a.probe b.probe * x)) := by
    unfold trace
    simp only [diag_apply]
    fun_prop
  exact (c.tendsto _).comp (layer_limit a b)

theorem features (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (f : Side P → W → ℂ),
      ∀ a b, glued n a b = innerC (f a) (f b) := by
  have h : 0 ≤ Product.step n := by unfold Product.step; positivity
  obtain ⟨Y,_,U,e⟩ := layer_pow (P:=P) h n
  refine ⟨Y,inferInstance,fun a w => trace (a.probe * U a w),fun a b => ?_⟩
  rw [glued,e,Matrix.mul_sum,Matrix.trace_sum,innerC]
  exact sum_congr rfl fun _ _ => by rw [← twin_mul,twin_trace]

def bilinear (Q : Side P → Side P → ℂ) (a : I → Side P) (b : J → Side P)
    (u : I → ℂ) (v : J → ℂ) := ∑ i, ∑ j, conj (u i) * v j * Q (a i) (b j)

omit [Fintype P] in
theorem superpose (f : Side P → W → ℂ) (a : I → Side P) (b : J → Side P)
    (u : I → ℂ) (v : J → ℂ) :
    bilinear (fun x y => innerC (f x) (f y)) a b u v =
      innerC (fun w => ∑ i, u i * f (a i) w) (fun w => ∑ j, v j * f (b j) w) := by
  unfold bilinear innerC
  conv_lhs => simp only [Finset.mul_sum]
  conv_rhs => simp only [map_sum,map_mul,Finset.sum_mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem inner_diag (f : W → ℂ) : (innerC f f).re = squares f := by
  simp only [innerC,Complex.re_sum,squares,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]

end Fold
end HH
