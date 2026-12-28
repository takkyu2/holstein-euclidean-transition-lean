module

public import Holstein.BareBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment

variable {X : Type} [Fintype X] [DecidableEq X]

variable {i j k : Infinity X} {D : Op (Infinity X)} {K : ℕ}
variable {w : Edge X → ℝ} {D₀ h b a β C : ℝ} {z : List (Visit X)}

theorem smul_letter (w : Edge X → ℝ) (t μ : ℝ) (C : ℝ) (B : Op (Infinity X)) (k : ℕ)
    (b a : ℝ) :
    letter w t μ k (realize t (header (C • B) b a)) =
      (C:ℂ) • letter w t μ k (realize t (header B b a)) := by
  have e : (complexify (C • B)).submatrix (number (K:=k)) (number (K:=k)) =
      (C:ℂ) • (complexify B).submatrix number number := by
    ext i j
    simp only [submatrix_apply,complexify,map_apply,Matrix.smul_apply,smul_eq_mul,
      Complex.ofReal_mul]
  simp only [letter,realize,header,insertion,localOp,slice,e,mul_smul_comm]

theorem smul_cut (w : Edge X → ℝ) (t μ : ℝ) (C : ℝ) (B : Op (Infinity X)) (k : ℕ)
    (b a : ℝ) (q : List (Plan X)) :
    approximate w t μ ((header (C • B) b a::q).map (realize t)) k =
      (C:ℂ) * approximate w t μ ((header B b a::q).map (realize t)) k := by
  simp only [approximate,List.map_cons,List.prod_cons,smul_letter,smul_mul_assoc,
    trace_smul,smul_eq_mul]

variable [Nonempty X]

theorem rescaled (hw : Budget w D₀) (h : ℝ) (B : Op (Infinity X))
    (g : ∀ k, Bnd (sectionOp B k) 1) (s : ∀ y ∈ z, Visit.valid y)
    (hb : 0 < b) (ha : 0 ≤ a) (C : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Tendsto (approximate w t (t^2*h)
        ((header (C • B) b a::visits z).map (realize t))) atTop
      (𝓝 ((C:ℂ) * result w t h (header B b a::visits z))) := by
  have m : ∀ y ∈ header B b a :: visits z, Sound y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|r
    · exact header_sound B hb ha g
    · exact scheduled s y r
  filter_upwards [simultaneous m] with t u
  exact ((convergence hw t (t^2*h) u (by simp)).const_mul (C:ℂ)).congr (fun k =>
    (smul_cut w t (t^2*h) C B k b a (visits z)).symm)

theorem bounded_source (hw : Budget w D₀) (h : ℝ) (B : Op (Infinity X))
    (p : 0 < C) (g : ∀ k, Bnd (sectionOp B k) C) (s : ∀ y ∈ z, Visit.valid y)
    (hb : 0 < b) (ha : 0 ≤ a) (hβ : 0 < β) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), Tendsto (approximate w t (t^2*h)
        ((header B b a::visits z).map (realize t))) atTop (𝓝 (result w t h (header B b a::visits z)))) ∧
    Tendsto (fun t => result w t h (header B b a :: visits z) / (partition w t (t^2*h) (β/t^2):ℂ))
      (𝓝[>] 0) (𝓝 ((observable w h (source B) b z : ℂ) /
        (Z (Flow.spin w h) (frame (Flow.spin w h)) β:ℂ))) := by
  let U := C⁻¹ • B
  have i : ∀ k, Bnd (sectionOp U k) 1 := fun k => qualify_scaled p (g k)
  have e : C • U = B := smul_inv_smul₀ p.ne' B
  have j := rescaled hw h U i s hb ha C
  rw [e] at j
  refine ⟨j.mono fun _ y => tendsto_nhds_limUnder ⟨_,y⟩,?_⟩
  have l := (source_limit hw h U i s hb ha hβ).const_mul (C:ℂ)
  have w₁ : observable w h (source B) b z = C * observable w h (source U) b z := by
    have o : source B = C • source U := congrArg source e.symm
    rw [o,observable,observable,mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul]
    ring
  rw [w₁,Complex.ofReal_mul,mul_div_assoc]
  refine l.congr' ?_
  filter_upwards [j] with t y
  rw [show result w t h (header B b a :: visits z) = _ from y.limUnder_eq,mul_div_assoc]

end Phase
end HH
