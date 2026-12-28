module

public import Holstein.IncidentPair

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {x y : Site X} {s r u v : Bool} {σ τ : Spins X}

variable {l : List (Visit X)} {w : Edge X → ℝ} {h : ℝ}

def visits (l : List (Visit X)) := l.flatMap Visit.plans

def insertSpin (w : Edge X → ℝ) (h : ℝ) (z : Visit X) :=
  kernel (Flow.spin w h) z.dt * spinUnit z.x z.y z.s z.r z.u z.v

def cutWeights (K : ℕ) (l : List (Visit X)) :=
  (l.map fun z => sumAmp K z.s z.r z.lag).prod

def weights (l : List (Visit X)) :=
  (l.map fun z => exactAmp z.s z.r z.lag).prod

def spinTrace (w : Edge X → ℝ) (h : ℝ) (l : List (Visit X)) :=
  weights l * trace (l.map (insertSpin w h)).prod

def cutSpin (w : Edge X → ℝ) (h : ℝ) (K : ℕ) (z : Visit X) :=
  kernel (Flow.spin w h) z.dt * endpoint K z.x z.y z.s z.r z.u z.v z.lag

theorem reorder (w : Edge X → ℝ) (h : ℝ) (K : ℕ) (l : List (Visit X)) :
    ((visits l).map (term w h K)).prod =
      (l.map (fun z => complexify (pad (atomGround K) (kernel (Flow.spin w h) z.dt)) *
        complexify (z.op K))).prod := by
  induction l with
  | nil => simp [visits]
  | cons z l ih =>
    rw [show visits (z::l) = z.plans ++ visits l by simp [visits],
      List.map_append,List.prod_append,Visit.visit_cut,ih,List.map_cons,List.prod_cons]

theorem to_spin (w : Edge X → ℝ) (h : ℝ) (K : ℕ) (l : List (Visit X)) (n : l ≠ []) :
    leading w h (visits l) K =
      trace (l.map (fun z => complexify (cutSpin w h K z))).prod := by
  rw [leading,reorder]
  have e := restrict_trace (atoms K) (fun z : Visit X => kernel (Flow.spin w h) z.dt)
    (fun z => complexify (z.op K)) l n
  simp only [cutSpin,cMul]
  exact e

theorem remove_scalar (w : Edge X → ℝ) (h : ℝ) (K : ℕ) (l : List (Visit X)) :
    (l.map (fun z => complexify (cutSpin w h K z))).prod =
      complexify (cutWeights K l • (l.map (insertSpin w h)).prod) := by
  induction l with
  | nil => simp [cutWeights,cIdentity]
  | cons z l ih =>
    rw [List.map_cons,List.prod_cons,ih,← cMul,cutSpin,evaluate,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,smul_smul,mul_comm (cutWeights K l)]
    simp only [cutWeights,List.map_cons,List.prod_cons,insertSpin]

omit [Fintype X] [DecidableEq X] in
theorem weights_limit (l : List (Visit X)) :
    Tendsto (fun K => cutWeights K l) atTop (𝓝 (weights l)) := by
  induction l with
  | nil => simp [cutWeights,weights]
  | cons z l ih =>
    simpa only [cutWeights,weights,List.map_cons,List.prod_cons] using
      (amp_limit z.s z.r z.lag).mul ih

theorem reduce_limit (w : Edge X → ℝ) (h : ℝ) (l : List (Visit X)) (n : l ≠ []) :
    Tendsto (leading w h (visits l)) atTop (𝓝 ((spinTrace w h l):ℂ)) := by
  have p := (weights_limit l).mul_const (trace (l.map (insertSpin w h)).prod)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp p).congr' ?_
  exact Eventually.of_forall fun K => by
    rw [to_spin w h K l n,remove_scalar,cTrace,trace_smul,smul_eq_mul];rfl

end EndTrace
end HH
