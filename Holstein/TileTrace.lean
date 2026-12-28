module

public import Holstein.BlocksZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Twist

open Matrix Heat

variable {B X Y : Type} [Fintype B] [Fintype X] [Fintype Y] [DecidableEq B]
    {K : ℕ} (E : B × X ↪ Y)
variable [DecidableEq X] [DecidableEq Y]

theorem bessel {U : Op (Basis X K)} (a : Ortho U) (v : Vec (Basis Y K)) :
    ∑ s : Pile B X K, (v ⬝ᵥ lift E (rowsM U s)) ^ 2 ≤ mass v := by
  let u := fun i : Pile B X K => phase E i * v (fill E i)
  have eq (s : Pile B X K) : v ⬝ᵥ lift E (rowsM U s) = rowsM U s ⬝ᵥ u := by
    rw [dotProduct_comm,lift,spread_dot (fill_inj E)]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply,u]
    ring
  simp_rw [eq]
  rw [(rowsM_orth a).parseval]
  refine le_trans (b:=mass (v ∘ fill E)) ?_ (restrict_mass (fill_inj E) v)
  exact le_of_eq (sum_congr rfl fun i _ => by
    simp only [u,mul_pow,sq (phase E i),phase_sq,one_mul,Function.comp_apply])

theorem jensen {U : Op (Basis X K)} (a : Ortho U) {A V : Op (Basis Y K)}
    (ha : Aᵀ = A) (g : Resolves A V) (β : ℝ) :
    ∑ s : Pile B X K, exp (-β * ev (lift E (rowsM U s)) A) ≤ Z A V β := by
  have q (s : Pile B X K) := exp_expect ha g ((lift_mass E (rowsM U s)).trans
    ((rowsM_orth a).mass_eq s)) β
  refine (sum_le_sum (s:=univ) (fun s _ => q s)).trans ?_
  rw [Finset.sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (weight_pos ..).le ((bessel E a _).trans_eq (g.1.mass_eq i))

omit [Fintype Y] [DecidableEq Y] in
theorem factor (B : Type) [Fintype B] [DecidableEq B] (A U : Op (Basis X K)) (β : ℝ) :
    (Z A U β) ^ Fintype.card B =
      ∑ s : Pile B X K, exp (-β * ∑ b, ev (U (s b)) A) := by
  simp only [Finset.mul_sum,Real.exp_sum]
  rw [← Fintype.prod_sum (κ:=fun _ : B => Basis X K) (fun _ i => exp (-β*ev (U i) A))]
  rw [prod_const,card_univ]
  rfl

variable {w : Edge X → ℝ} {W : Edge Y → ℝ} {t μ D F β A : ℝ}

theorem trace_le [Nonempty Y] {U : Op (Basis X K)} {V : Op (Basis Y K)}
    (hu : Frame w t U) (hv : Frame W t V) (hb : 0 < β)
    (cost : ∀ f : B → Vec (Basis X K), (∀ b, mass (f b) = 1) →
      ev (assemble E f) (ham K W t μ) ≤ (∑ b, ev (f b) (ham K w t μ)) + A) :
    exp (-β*A) * (Z (ham K w t μ) U β) ^ Fintype.card B ≤ Z (ham K W t μ) V β := by
  refine le_trans ?_ (jensen E hu.1.1 (ham_sym ..) (hv.eigen μ) β)
  rw [factor B,Finset.mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← exp_add,exp_le_exp]
  have p := cost (fun b => U (s b)) (fun _ => hu.norm _)
  change _ ≤ -β * ev (assemble E fun b => U (s b)) (ham K W t μ)
  linarith [mul_le_mul_of_nonneg_left p hb.le]

theorem free_le [Nonempty X] [Nonempty Y] (hw : Budget w D) (hW : Budget W F)
    (hb : 1 ≤ β)
    (cost : ∀ K (f : B → Vec (Basis X K)), (∀ b, mass (f b) = 1) →
      ev (assemble E f) (ham K W t μ) ≤ (∑ b, ev (f b) (ham K w t μ)) + A) :
    size B * vol X * free w t β μ - A ≤ vol Y * free W t β μ := by
  choose U a using fun k => exists_frame k w t
  choose V b using fun k => exists_frame k W t
  have p : 0 < β := by linarith
  have q := le_of_tendsto_of_tendsto
    (((partition_limit hw hb a μ).pow (Fintype.card B)).const_mul (exp (-β*A)))
    (partition_limit hW hb b μ)
    (Eventually.of_forall fun k => trace_le E (a k) (b k) p (cost k))
  rw [← free_exp hw hb,← free_exp hW hb,← Real.exp_nat_mul,← exp_add,exp_le_exp] at q
  apply le_of_mul_le_mul_left _ p
  unfold size
  linarith

end Twist
end HH
