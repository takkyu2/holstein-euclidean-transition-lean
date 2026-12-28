module

public import Holstein.Tags

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

def piece (A : Op (Basis X K)) (a : Tags X K) : Op (Spins X) :=
  A.submatrix (fillIn a) (fillIn a)

omit [Fintype X] [DecidableEq X] in
theorem piece_T (ha : Aᵀ = A) (a : Tags X K) : (piece A a)ᵀ = piece A a :=
  congrArg (fun M => piece M a) ha

theorem piece_ev (a : Tags X K) (v : Vec (Spins X)) (A : Op (Basis X K)) :
    ev v (piece A a) = ev (spread (fillIn a) v) A :=
  (spread_ev (filling _) (A:=piece A a) (B:=A) (fun _ _ => rfl) v).symm

def Blocked (A : Op (Basis X K)) : Prop := ∀ i j, code i ≠ code j → A i j = 0

def stitch (A : Op (Basis X K)) : Op (Basis X K) :=
  of fun i => spread (fillIn (code i)) (frame (piece A (code i)) (arrows i))

theorem stitch_entry (a b : Tags X K) (σ τ : Spins X) :
    stitch A (fillIn a σ) (fillIn b τ) =
      if a = b then frame (piece A a) σ τ else 0 := by
  change spread (fillIn a) ((frame (piece A a)) σ) (fillIn b τ) = _
  by_cases h : a = b
  · subst b
    rw [spread_on (filling _),ite_eq_left rfl]
  · rw [ite_eq_right h]
    apply spread_off
    rintro ⟨ρ,e⟩
    exact h (congrArg code e)

theorem stitch_dot (ha : Aᵀ = A) : Ortho (stitch A) := by
  intro i j
  let a := code i
  let b := code j
  let σ := arrows i
  let τ := arrows j
  change spread (fillIn a) (frame (piece A a) σ) ⬝ᵥ stitch A (fillIn b τ) = _
  rw [spread_dot (filling a),dotProduct]
  by_cases h : a = b
  · have e : (frame (piece A a) σ ⬝ᵥ frame (piece A a) τ) = _ :=
      (complete (piece_T ha a)).1 σ τ
    simp only [Function.comp_apply,stitch_entry,← h,ite_true]
    rw [← dotProduct,e]
    have u : i = j ↔ σ = τ := ⟨fun p => congrArg arrows p,
      fun p => show fillIn a σ = fillIn b τ by rw [h,p]⟩
    exact if_congr u.symm rfl rfl
  · have n : i ≠ j := fun p => h (congrArg code p)
    simp [Function.comp_apply,stitch_entry,Ne.symm h,n]

theorem stitch_map (h : Blocked A) (a : Tags X K) (v : Vec (Spins X)) :
    A *ᵥ spread (fillIn a) v = spread (fillIn a) (piece A a *ᵥ v) := by
  funext i
  by_cases p : i ∈ Set.range (fillIn a)
  · obtain ⟨σ,rfl⟩ := p
    rw [spread_on (filling a)]
    exact congrFun (spread_mul (filling a) (A:=piece A a) (B:=A) (fun _ _ => rfl) v) σ
  · rw [spread_off _ p]
    change A i ⬝ᵥ spread (fillIn a) v = 0
    rw [dotProduct_comm,spread_dot (filling a),dotProduct]
    refine sum_eq_zero fun σ _ => ?_
    rw [Function.comp_apply,h i _ (fun e => p ⟨arrows i,?_⟩),mul_zero]
    exact congrArg (fun b => fillIn b (arrows i)) e.symm

theorem stitched (ha : Aᵀ = A) (h : Blocked A) : Resolves A (stitch A) := by
  refine ⟨stitch_dot ha,?_⟩
  intro i
  let a := code i
  let σ := arrows i
  change A *ᵥ spread (fillIn a) (frame (piece A a) σ) =
    ev (spread (fillIn a) (frame (piece A a) σ)) A • _
  rw [stitch_map h,← piece_ev,(complete (piece_T ha a)).2]
  funext j
  change _ = _ * spread (fillIn a) (frame (piece A a) σ) j
  by_cases p : j ∈ Set.range (fillIn a)
  · obtain ⟨τ,rfl⟩ := p
    rw [spread_on (filling a),spread_on (filling a)]
    rfl
  · rw [spread_off _ p,spread_off _ p,mul_zero]

theorem finite_split (ha : Aᵀ = A) (h : Blocked A) (β : ℝ) :
    exp (logZ A β) = ∑ a, exp (logZ (piece A a) β) := by
  rw [value ha (stitched ha h),Real.exp_log (Z_pos ..),Z,
    ← Equiv.sum_comp (tagEquiv X K),Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [logZ,Real.exp_log (Z_pos ..),Z]
  refine sum_congr rfl fun σ _ => ?_
  change exp (-β * ev (spread (fillIn a) (frame (piece A a) σ)) A) =
    exp (-β * ev (frame (piece A a) σ) (piece A a))
  rw [piece_ev]

end Flow
end HH
