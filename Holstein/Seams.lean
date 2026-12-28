module

public import Holstein.Face

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Twist Heat
variable {d m l L q : ℕ} [NeZero m] [NeZero l] [NeZero L]
variable {K : ℕ}

theorem kinetic_edges (h : 3 ≤ L) (u : Vec (Basis (Index d m L) K)) :
    ev u (kinetic K (wire d m L)) =
      ∑ x, ∑ a : Slot d m, ev u (JW (I:=Index d m L) (x,x + offset a) (hop K)) := by
  rw [kinetic,ev_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [ev_smul,wire,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  exact graph_sum h x fun y => ev u (JW (x,y) (hop K))

theorem slots (d m : ℕ) : size (Slot d m) = m + 2*(d:ℝ) := by
  simp [size,Slot,mul_comm]

theorem hop_sum (h : 3 ≤ l) (H : 3 ≤ L) (a : q*l ≤ L)
    (f : Box d q → Vec (Basis (Index d m l) K)) (hf : ∀ b, mass (f b) = 1) :
    |ev (assemble (packing d m a) f) (kinetic K (wire d m L)) -
      ∑ b, ev (f b) (kinetic K (wire d m l))| ≤
    (size (Index d m L) - size (Box d q) * size (Index d m l)) * ((m + 2*(d:ℝ))*16) +
      size (Box d q) * (2*d*(size (Index d m l)*32/l)) := by
  let E := packing d m a
  let F := fun e => ev (assemble E f) (JW e (hop K))
  have hp (e) : |F e| ≤ 16 := by
    exact (((hop_bound K).JW' e).expect (assemble E f)).trans_eq
      (by rw [unit E f hf,mul_one])
  let row := fun (x : Index d m L) => ∑ j : Slot d m, F (x,x + offset j)
  have r (x) : |row x| ≤ (m + 2*(d:ℝ))*16 := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun j _ => hp _)).trans_eq ?_)
    rw [sum_const_univ,slots]
  have k := injection_remainder E row _ r
  rw [size_prod (Box d q) (Index d m l),Fintype.sum_prod_type (f:=fun i => row (E i))] at k
  rw [kinetic_edges H]
  refine (abs_sub_le _ (∑ b, ∑ x, row (E (b,x))) _).trans (add_le_add k ?_)
  rw [← sum_sub_distrib,← sum_const_univ]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b _ => ?_)
  rw [kinetic_edges h]
  simp_rw [← hop_map E f hf b]
  exact same_edges h H a b F hp

def loss (d m : ℕ) (t μ : ℝ) := 8*(m+2*(d:ℝ))*|t|+μ
def seam (d l : ℕ) (t : ℝ) := 32*d*|t|/l

theorem ham_sum (h : 3 ≤ l) (H : 3 ≤ L) (a : q*l ≤ L)
    (t μ : ℝ) (f : Box d q → Vec (Basis (Index d m l) K)) (hf : ∀ b, mass (f b) = 1) :
    ev (assemble (packing d m a) f) (ham K (wire d m L) t μ) ≤
      (∑ b, ev (f b) (ham K (wire d m l) t μ)) +
      ((vol (Index d m L) - size (Box d q)*vol (Index d m l))*loss d m t μ +
        size (Box d q)*vol (Index d m l)*seam d l t) := by
  rw [hamiltonian _ f hf (wire d m l)]
  have r := mul_le_mul_of_nonneg_left (hop_sum h H a f hf) (abs_nonneg t)
  rw [← abs_mul] at r
  unfold loss seam vol
  simp only [div_eq_mul_inv] at r ⊢
  linarith [(abs_le.mp r).1]

theorem torus_le (d m : ℕ) [NeZero m] (h : 3 ≤ l) (H : 3 ≤ L) (a : q*l ≤ L)
    {β : ℝ} (hb : 1 ≤ β) (t μ : ℝ) :
    size (Box d q) * vol (Index d m l) *
      (free (wire d m l) t β μ - seam d l t + loss d m t μ) ≤
      vol (Index d m L) * (free (wire d m L) t β μ + loss d m t μ) := by
  have r := Twist.free_le (packing d m a) (budget d m h) (budget d m H) hb
    (fun _ => ham_sum h H a t μ)
  linarith

end Z8
end HH
