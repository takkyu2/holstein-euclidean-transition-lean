module

public import Holstein.EntireC

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D R t μ β : ℝ}

def peierls (A : Edge X → ℝ) (s : ℂ) : Hops X :=
  fun e r => Complex.exp (-Complex.I * (sign r:ℂ) * (s * A e) / 2)

omit [Fintype X] [DecidableEq X] in
theorem peierls_holo (A : Edge X → ℝ) : Holomorphic (peierls A) := by
  intro e r
  unfold peierls
  fun_prop

omit [Fintype X] [DecidableEq X] in
theorem physical (A : Edge X → ℝ) (s : ℝ) :
    peierls A s = fun e => Bridge.half (s * A e) := by
  funext e r
  simp [peierls,Bridge.half]

omit [Fintype X] [DecidableEq X] in
theorem at_origin (A : Edge X → ℝ) : peierls A 0 = fun _ _ => 1 := by
  funext e r
  simp [peierls]

theorem reflect_edge (K : ℕ) (e : Edge X) (z : Bool → ℂ) :
    edgeC K e (fun r => z (!r)) = (edgeC K e z)ᵀ := by
  have k (A : Op (Duo K)) : (complexify (JW e A))ᵀ = complexify (JW e Aᵀ) := by
    rw [← JW_T];rfl
  simp only [edgeC,Fintype.sum_bool,Bool.not_true,Bool.not_false,Bridge.inbound,ite_true,
    Bool.false_eq_true,ite_false,transpose_add,transpose_smul,k,transpose_transpose]
  exact add_comm ..

theorem reflect_heat (K : ℕ) (w : Edge X → ℝ) (t μ β : ℝ) (A : Edge X → ℝ) (s : ℂ) :
    generator K w t μ β (peierls A (-s)) = (generator K w t μ β (peierls A s))ᵀ := by
  have h (e : Edge X) : peierls A (-s) e = fun r => peierls A s e (!r) := by
    funext r; simp [peierls]
  have d : (complexify (diagonal total : Op (Basis X K)))ᵀ =
      complexify (diagonal total : Op (Basis X K)) := by
    ext i j; by_cases a : i = j <;> simp [a,complexify,Ne.symm]
  simp only [generator,shiftC,kineticC,h,reflect_edge,transpose_add,transpose_sum,
    transpose_smul,d,diagonalC,diagonal_transpose]

def crystalZ (w : Edge X → ℝ) (t μ β : ℝ) (A : Edge X → ℝ) (s : ℂ) :=
  partitionC w t μ β (peierls A s)

theorem reflect_Z (w : Edge X → ℝ) (t μ β : ℝ) (A : Edge X → ℝ) (s : ℂ) :
    crystalZ w t μ β A (-s) = crystalZ w t μ β A s := by
  have p : cutZ w t μ β (peierls A (-s)) (fun _ => 1) =
      cutZ w t μ β (peierls A s) (fun _ => 1) := by
    funext K
    rw [cutZ,cutZ,Matrix.one_mul,Matrix.one_mul,reflect_heat,Matrix.exp_transpose,trace_transpose]
  rw [crystalZ,crystalZ,partitionC,partitionC,traceC,traceC,p]

theorem peierls_entire (hw : Budget w D) (t μ : ℝ) (b : 0 < β) (A : Edge X → ℝ) :
    Differentiable ℂ (crystalZ w t μ β A) :=
  entire hw (peierls_holo A) t μ b (compatible_one X)

theorem origin_Z [Nonempty X] (hw : Budget w D) (t μ : ℝ) (b : 0 < β) (A : Edge X → ℝ) :
    crystalZ w t μ β A 0 = (Heat.partition w t μ β : ℂ) := by
  rw [crystalZ,at_origin,match_partition hw _ _ b]

end Product
end HH
