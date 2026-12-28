module

public import Holstein.Factor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Twist

open Matrix Heat

variable {B X Y : Type} [Fintype B] [Fintype X] [Fintype Y] [DecidableEq B]
    {K : ℕ} (E : B × X ↪ Y)

omit [DecidableEq B] in
theorem local_observable (F : Ion K → ℝ) (s : Pile B X K) :
    (∑ x, F (fill E s x)) = (∑ b, ∑ i, F (s b i)) +
      (vol Y - size B * vol X) * F (vac false) := by
  have q : ∑ p : B × Site X, (F (s p.1 p.2) - F (vac false)) =
      ∑ x, (F (fill E s x) - F (vac false)) :=
    Fintype.sum_of_injective (place E) (place E).injective _ _
      (fun i h => by rw [outside E s i h,sub_self]) (fun i => by rw [at_place])
  rw [sum_sub_distrib,sum_sub_distrib,Fintype.sum_prod_type] at q
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Site,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at q
  unfold vol size
  linarith

variable [DecidableEq X] [DecidableEq Y]

def assemble (f : B → Vec (Basis X K)) := lift E (pureVec f)

theorem unit (f : B → Vec (Basis X K)) (h : ∀ b, mass (f b) = 1) :
    mass (assemble E f) = 1 := (lift_mass ..).trans (pure_mass f h)

theorem hop_map (f : B → Vec (Basis X K)) (h : ∀ b, mass (f b) = 1)
    (b : B) (e : Edge X) :
    ev (assemble E f) (JW (edge E b e) (hop K)) = ev (f b) (JW e (hop K)) :=
  (lift_ev E _ _ _ (local_jw E b e)).trans (product_ev f h b _)

theorem diag_map (f : B → Vec (Basis X K)) (h : ∀ b, mass (f b) = 1)
    (F : Ion K → ℝ) :
    ev (assemble E f) (diagonal fun s => ∑ x, F (s x)) =
      (∑ b, ev (f b) (diagonal fun s => ∑ i, F (s i))) +
      (vol Y - size B * vol X) * F (vac false) := by
  let c := (vol Y - size B * vol X) * F (vac false)
  let g : Basis X K → ℝ := fun s => ∑ i, F (s i)
  rw [assemble,lift_ev E _ (diagonal (fun s => (∑ b, g (s b)) + c)) _ ?_,← mean_sum f h]
  · rw [ev_diag,ev_diag]
    simp_rw [add_mul]
    rw [sum_add_distrib,← Finset.mul_sum,show (∑ i, pureVec f i ^ 2) = 1 from pure_mass f h,
      mul_one]
  · intro s t
    by_cases hs : s = t
    · subst t
      rw [phase_sq,one_mul,diagonal_apply_eq,diagonal_apply_eq,local_observable]
    · simp [hs,(fill_inj E).ne hs]

theorem hamiltonian (f : B → Vec (Basis X K)) (h : ∀ b, mass (f b) = 1)
    (w : Edge X → ℝ) (W : Edge Y → ℝ) (t μ : ℝ) :
    ev (assemble E f) (ham K W t μ) = (∑ b, ev (f b) (ham K w t μ)) +
      (vol Y - size B * vol X) * μ -
      t * (ev (assemble E f) (kinetic K W) - ∑ b, ev (f b) (kinetic K w)) := by
  simp only [ham,ev_sub,ev_smul,sum_sub_distrib,← Finset.mul_sum]
  have a := diag_map E f h atom
  have q := diag_map E f h charge
  change ev _ (diagonal energy) = (∑ b, ev (f b) (diagonal energy)) + _ at a
  change ev _ (diagonal total) = (∑ b, ev (f b) (diagonal total)) + _ at q
  have e : atom (vac (K:=K) false) = 0 := by simp [atom,vac]
  have r : charge (vac (K:=K) false) = -1 := by simp [charge,vac,sign]
  rw [a,q,e,r]
  ring

end Twist
end HH
