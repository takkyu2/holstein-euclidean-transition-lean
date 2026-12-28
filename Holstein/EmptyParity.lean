module

public import Holstein.ThermalArrival

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {X : Type} [Fintype X] [DecidableEq X]

variable {t h b C : ℝ} {B : Op (Infinity X)}

def sector (B : Op (Infinity X)) (u : ℝ) (s : Bool) : Event X := (u,s,complexify B)
def numerator (t h b : ℝ) (s : Bool) (B : Op (Infinity X)) :=
  Word.full (fun _ => 1) t (t^2*h) [sector B (b/t^2) s]
def normalized (t h b : ℝ) (s : Bool) (B : Op (Infinity X)) :=
  numerator t h b s B / (partition (fun _ : Edge X => 1) t (t^2*h) (b/t^2):ℂ)
def combined (t h b : ℝ) (B : Op (Infinity X)) :=
  normalized t h b false B + normalized t h b true B

theorem secondary {I : Type} [DecidableEq I] (d : I → Bool) :
    Word.select d false + Word.select d true = 1 := by
  ext i j
  by_cases h : i=j
  · subst j;cases e : d i <;> simp [Word.select,e]
  simp [Word.select,h]

theorem split_cut (t h b : ℝ) (B : Op (Infinity X)) (K : ℕ) :
    let H := ham K (fun _ : Edge X => 1) t (t^2*h)
    approximate (fun _ => 1) t (t^2*h) [sector B (b/t^2) false] K +
      approximate (fun _ => 1) t (t^2*h) [sector B (b/t^2) true] K =
      ((trace (kernel H (b/t^2) * sectionOp B K):ℝ):ℂ) := by
  dsimp only
  simp only [approximate,letter,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    sector,insertion,localOp,slice]
  rw [← trace_add,← mul_add,← add_mul,secondary,one_mul,← cTrace,cMul]
  rfl

theorem scale_single (t h b C : ℝ) (B : Op (Infinity X)) (s : Bool) (K : ℕ) :
    approximate (fun _ => 1) t (t^2*h) [sector (C • B) (b/t^2) s] K =
      (C:ℂ) * approximate (fun _ => 1) t (t^2*h) [sector B (b/t^2) s] K := by
  have e : (complexify (C • B)).submatrix (number (K:=K)) (number (K:=K)) =
      (C:ℂ) • (complexify B).submatrix number number := by
    ext i j
    simp only [submatrix_apply,complexify,map_apply,Matrix.smul_apply,smul_eq_mul,
      Complex.ofReal_mul]
  simp only [approximate,letter,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    sector,insertion,localOp,slice,e,mul_smul_comm,trace_smul,smul_eq_mul]

theorem sector_ok {u : ℝ} (p : 0 < u) (a : ∀ k, Bnd (sectionOp B k) 1) (s : Bool) :
    Word.Regular [sector B u s] := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  exact ⟨p,fun k => qualify (a k)⟩

variable [Nonempty X]

theorem sector_limit (p : 0 < b/t^2) (h : ℝ) (g : 0 < C) (a : ∀ k, Bnd (sectionOp B k) C)
    (s : Bool) :
    Tendsto (approximate (fun _ => 1) t (t^2*h) [sector B (b/t^2) s]) atTop
      (𝓝 (numerator t h b s B)) ∧
    numerator t h b s B = (C:ℂ) * numerator t h b s (C⁻¹ • B) := by
  let U := C⁻¹ • B
  have u := sector_ok (B:=U) p (fun k => qualify_scaled g (a k)) s
  have r := convergence (complete_budget X) t (t^2*h) u (by simp)
  have e : C • U = B := smul_inv_smul₀ g.ne' B
  have j := (r.const_mul (C:ℂ)).congr (fun k => (scale_single t h b C U s k).symm)
  rw [e] at j
  exact ⟨tendsto_nhds_limUnder ⟨_,j⟩,j.limUnder_eq⟩

theorem complete_empty (p : 0 < b/t^2) (h : ℝ) (g : 0 < C) (a : ∀ k, Bnd (sectionOp B k) C) :
    Tendsto (fun k =>
      ((trace (kernel (ham k (fun _ : Edge X => 1) t (t^2*h)) (b/t^2) * sectionOp B k):ℝ):ℂ) /
        (partition (fun _ : Edge X => 1) t (t^2*h) (b/t^2):ℂ)) atTop
      (𝓝 (combined t h b B)) := by
  have q := ((sector_limit p h g a false).1.add (sector_limit p h g a true).1)
  simp only [split_cut] at q
  rw [combined,normalized,normalized,← add_div]
  exact q.div_const _

end T5
end HH
