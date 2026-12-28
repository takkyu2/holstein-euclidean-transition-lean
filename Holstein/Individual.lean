module

public import Holstein.MarkedCell

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {x y : Site X} {s r u v : Bool} {σ τ : Spins X}

def pairFull (x : Site X) : Op (Infinity X) :=
  of fun a b => if Function.update a x (b x) = b then
    unitM (false,false) (false,true) (a x).1 (b x).1 * pairW (b x).2 (a x).2 else 0

theorem pair_section (x : Site X) (K : ℕ) :
    sectionOp (pairFull x) K = loc x (pairOp K) := by
  ext a b
  have e : Function.update (number a) x (number b x) = number (Function.update a x (b x)) := by
    funext i
    by_cases h : i=x <;> simp [h,number]
  simp only [sectionOp,submatrix_apply,pairFull,of_apply,e,number_inj.eq_iff,loc,embed,
    pairOp,tensor,bare]
  rfl

theorem individual (x : Site X) (K : ℕ) : Bnd (sectionOp (pairFull x) K) 1 := by
  rw [pair_section]; exact (pair_bound K).loc' x

omit [Fintype X] in
theorem vac_update (K : ℕ) (x : Site X) (σ τ : Spins X) :
    Function.update (atomGround K σ) x (atomGround K τ x) = atomGround K τ ↔
    Function.update σ x (τ x) = τ := by
  rw [same_off_site,same_off_site]
  refine ⟨fun h i n => congrArg (fun z : Ion K => z.1.2) (h i n),?_⟩
  exact fun h i n => congrArg vac (h i n)

def lower (x : Site X) := loc x (unitM false true)

theorem pair_compression (x : Site X) (K : ℕ) :
    (loc x (pairOp K)).submatrix (atomGround K) (atomGround K) =
      exp (-2) • lower x := by
  ext σ τ
  simp only [submatrix_apply,lower,loc,embed,of_apply,vac_update,Matrix.smul_apply,smul_eq_mul]
  simp only [pairOp,tensor,unitM,bare,of_apply,atomGround,vac,Fin.val_zero,pair_vacuum,
    Prod.mk.injEq,true_and]
  split_ifs <;> ring

theorem pair_source (x : Site X) : source (pairFull x) = exp (-2) • lower x := by
  rw [source,pair_section,pair_compression]

theorem low_bound (x : Site X) : Bnd (source (pairFull x)) 1 := by
  rw [pair_source]
  refine (((unitM_bound false true).loc' x).smul _).mono ?_
  rw [mul_one,abs_of_pos (exp_pos _),exp_le_one_iff]
  norm_num

variable {m k : ℕ}

theorem pair_move (c : Bool) :
    mobile (fun i : Fin m => source (pairFull (c,i))) := by
  intro p i σ τ
  dsimp only
  rw [pair_source,pair_source,Matrix.smul_apply,Matrix.smul_apply]
  exact congrArg (exp (-2) • ·) (single_entry (fun _ => p) (c,i) (unitM false true) σ τ)

theorem physical_pin [NeZero m] (h : ℝ) {b : ℝ} (hb : 0 ≤ b)
    {z : Fin k → Visit Unit} (v : ∀ j, (z j).valid) (c : Bool) (i : Fin m) :
    univ.expect (fun x => ‖response h b (source (pairFull (c,i))) z x -
      univ.expect (touched h b (fun j : Fin m => source (pairFull (c,j))) z)‖^2) ≤
      8*Mark.collision (k+1) m :=
  fixed_label h hb (pair_move c) (fun _ => low_bound _) v i

end EndTrace
end HH
