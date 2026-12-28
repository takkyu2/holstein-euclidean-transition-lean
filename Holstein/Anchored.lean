module

public import Holstein.FirstCell

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {e : I → J}

theorem anchored {S : Type} (a : Function.Injective e)
    (R : Op I) (G : COp J) (M : S → Op I) (F : S → COp J) (q : List S) :
    trace (complexify (pad e R) * G *
      (q.map (fun x => complexify (pad e (M x)) * F x)).prod) =
    trace (complexify R * G.submatrix e e *
      (q.map (fun x => complexify (M x) * (F x).submatrix e e)).prod) := by
  let u := fun z : Option S => z.elim R M
  let v := fun z : Option S => z.elim G F
  have h := restrict_trace a u v (none::q.map some) (by simp)
  simpa only [List.map_cons,List.prod_cons,List.map_map,u,v,Function.comp_def,
    Option.elim_none,Option.elim_some] using h

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {x y : Site X} {s r u v : Bool} {σ τ : Spins X}

def header (B : Op (Infinity X)) (b u : ℝ) : Plan X :=
  (.extended b u,false,complexify B)

def source (B : Op (Infinity X)) : Op (Spins X) :=
  (sectionOp B 0).submatrix (atomGround 0) (atomGround 0)

theorem header_sound (B : Op (Infinity X)) {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (g : ∀ k, Bnd (sectionOp B k) 1) : Sound (header B b a) :=
  ⟨⟨hb,ha⟩,fun k => qualify (g k)⟩

theorem compress_source (B : Op (Infinity X)) (b a : ℝ) (K : ℕ) :
    (insertion K (realize 1 (header B b a))).submatrix (atomGround K) (atomGround K) =
       complexify (source B) := by
  ext σ τ
  simp only [submatrix_apply,insertion,localOp,select,diagonal_mul,vacuum_even,
    slice,realize,header,ite_true,one_mul]
  rfl

def observable (w : Edge X → ℝ) (h : ℝ) (B : Op (Spins X)) (b : ℝ)
    (l : List (Visit X)) :=
  weights l * trace (kernel (Flow.spin w h) b * B * (l.map (insertSpin w h)).prod)

theorem add_source (w : Edge X → ℝ) (h : ℝ) (B : Op (Infinity X)) (b a : ℝ)
    (l : List (Visit X)) (K : ℕ) :
    leading w h (header B b a :: visits l) K = ((cutWeights K l *
      trace (kernel (Flow.spin w h) b * source B * (l.map (insertSpin w h)).prod) : ℝ) : ℂ) := by
  rw [leading,List.map_cons,List.prod_cons,reorder]
  have g := anchored (atoms K) (kernel (Flow.spin w h) b)
    (insertion K (realize 1 (header B b a))) (fun z : Visit X => kernel (Flow.spin w h) z.dt)
    (fun z => complexify (z.op K)) l
  rw [compress_source] at g
  refine g.trans ?_
  have p (z : Visit X) :
      complexify (kernel (Flow.spin w h) z.dt) *
        (complexify (z.op K)).submatrix (atomGround K) (atomGround K) =
        complexify (cutSpin w h K z) := by rw [cutSpin,cMul];rfl
  simp_rw [p]
  rw [remove_scalar,← cMul,← cMul,cTrace,Matrix.mul_smul,trace_smul,smul_eq_mul]

end EndTrace
end HH
