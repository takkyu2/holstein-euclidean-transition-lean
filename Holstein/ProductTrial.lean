module

public import Holstein.GroupTrial

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


variable {I K : Type} [Fintype I] [Fintype K]

theorem pair_sum (f : Vec I) (g : Vec K) :
    ∑ p : I × K, f p.1 * g p.2 = (∑ i, f i) * (∑ j, g j) := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul]

theorem ev_tensor (U A : Op I) (V B : Op K) (i : I × K) :
    ev (tensor U V i) (tensor A B) = ev (U i.1) A * ev (V i.2) B := by
  have q (j : I × K) : (tensor A B *ᵥ tensor U V i) j =
      (A *ᵥ U i.1) j.1 * (B *ᵥ V i.2) j.2 := by
    rw [mulVec,mulVec,mulVec,dotProduct,dotProduct,dotProduct,
      ← pair_sum (fun k => A j.1 k * U i.1 k) (fun l => B j.2 l * V i.2 l)]
    exact sum_congr rfl fun k _ => by simp only [tensor,of_apply];ring
  rw [ev,ev,ev,dotProduct,dotProduct,dotProduct,← pair_sum
    (fun j => U i.1 j * (A *ᵥ U i.1) j) (fun j => V i.2 j * (B *ᵥ V i.2) j)]
  refine sum_congr rfl fun j _ => ?_
  rw [q]
  simp only [tensor,of_apply];ring

theorem bernoulli_log (a b : ℝ) :
    a*b*log (a*b) = a*log a*b + a*(b*log b) := by
  by_cases u : a=0
  · simp [u]
  by_cases v : b=0
  · simp [v]
  rw [log_mul u v];ring

variable {X : Type} [Fintype X] [DecidableEq X]


def prior (A B : Cell.Spin) (i : Double X) :=
  toss (Cell.len A) i.1 * toss (Cell.len B) i.2
def trial (X : Type) [Fintype X] (U V : Op Bool) :=
  tensor (productFrame X U) (productFrame X V)
def avg (A B : Cell.Spin) (U V : Op Bool) (M : Op (Double X)) :=
  ∑ i, prior A B i * ev (trial X U V i) M

theorem prior_sum (X : Type) [Fintype X] [DecidableEq X] (A B : Cell.Spin) :
    ∑ i : Double X, prior A B i = 1 := by
  rw [show prior (X:=X) A B = (fun i => toss (Cell.len A) i.1 * toss (Cell.len B) i.2)
    from rfl,pair_sum,toss_sum,toss_sum,one_mul]

omit [DecidableEq X] in
theorem prior_nn {A B : Cell.Spin} (a : Cell.Valid A) (b : Cell.Valid B) (i : Double X) :
    0 ≤ prior A B i :=
  mul_nonneg (prod_nonneg (fun _ _ => coin_nn (Cell.len_nonneg _) a.len_le _))
    (prod_nonneg (fun _ _ => coin_nn (Cell.len_nonneg _) b.len_le _))

theorem prior_log (X : Type) [Fintype X] [DecidableEq X] (A B : Cell.Spin) :
    ∑ i : Double X, prior A B i * log (prior A B i) =
    -size X * (Cell.entropy (Cell.len A) + Cell.entropy (Cell.len B)) := by
  simp only [prior,bernoulli_log,sum_add_distrib]
  rw [pair_sum (fun i => toss (Cell.len A) i * log (toss (Cell.len A) i)),
    pair_sum _ (fun i => toss (Cell.len B) i * log (toss (Cell.len B) i)),
    toss_sum,toss_sum,toss_log,toss_log]
  ring

theorem avg_tensor (A B : Cell.Spin) (U V : Op Bool) (M N : Op (GroupState X)) :
    avg A B U V (tensor M N) = groupAv A U M * groupAv B V N := by
  simp only [avg,trial,ev_tensor,groupAv,prior]
  rw [← pair_sum (fun i => toss (Cell.len A) i * ev (productFrame X U i) M)
    (fun i => toss (Cell.len B) i * ev (productFrame X V i) N)]
  exact sum_congr rfl fun _ _ => by ring

end Macro
end HH
