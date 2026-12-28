module

public import Holstein.SpinWordBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace EndTrace

open Matrix Heat Flow Word

variable {X : Type} [Fintype X] [DecidableEq X] (ρ : Bool → Equiv.Perm X)

def site : Equiv.Perm (Site X) where
  toFun x := (x.1,ρ x.1 x.2)
  invFun x := (x.1,(ρ x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

def line : Equiv.Perm (Edge X) := Equiv.prodCongr (ρ false) (ρ true)

def config : Equiv.Perm (Spins X) := Equiv.arrowCongr (site ρ) (Equiv.refl Bool)

omit [Fintype X] [DecidableEq X] in
theorem read (σ : Spins X) (x : Site X) : config ρ σ (site ρ x) = σ x := by
  change σ ((site ρ).symm (site ρ x)) = _
  rw [Equiv.symm_apply_apply]

omit [Fintype X] [DecidableEq X] in
theorem off (x : Site X) (e : Edge X) : Off (site ρ x) (line ρ e) ↔ Off x e := by
  change (site ρ x ≠ site ρ (left e) ∧ site ρ x ≠ site ρ (right e)) ↔ _
  simp only [(site ρ).injective.ne_iff,Off]

omit [Fintype X] in
theorem single_iff (x : Site X) (σ τ : Spins X) :
    Function.update (config ρ σ) (site ρ x) (config ρ τ (site ρ x)) = config ρ τ ↔
    Function.update σ x (τ x) = τ := by
  rw [same_off_site,same_off_site]
  constructor
  · intro h i hi
    simpa only [read] using h _ ((site ρ).injective.ne hi)
  intro h i hi
  obtain ⟨j,rfl⟩ := (site ρ).surjective i
  rw [read,read,h j (fun z => hi (congrArg (site ρ) z))]

omit [Fintype X] in
theorem edge_iff (e : Edge X) (σ τ : Spins X) :
    put (line ρ e) (config ρ σ) (view (line ρ e) (config ρ τ)) = config ρ τ ↔
    put e σ (view e τ) = τ := by
  rw [same_off_bond,same_off_bond]
  constructor
  · intro h i hi
    simpa only [read] using h _ ((off ρ i e).mpr hi)
  intro h i hi
  obtain ⟨j,rfl⟩ := (site ρ).surjective i
  rw [read,read,h j ((off ρ j e).mp hi)]

theorem single_entry (x : Site X) (A : Op Bool) (σ τ : Spins X) :
    loc (site ρ x) A (config ρ σ) (config ρ τ) = loc x A σ τ := by
  simp only [loc,embed,of_apply,single_iff]
  simp only [read]

theorem edge_entry (e : Edge X) (σ τ : Spins X) :
    bond (line ρ e) recovery (config ρ σ) (config ρ τ) = bond e recovery σ τ := by
  have h (u : Spins X) : view (line ρ e) (config ρ u) = view e u :=
    Prod.ext (read ρ u (left e)) (read ρ u (right e))
  simp only [bond,embed,of_apply,edge_iff]
  simp only [h]

omit [DecidableEq X] in
theorem same_charge (σ : Spins X) : axial (config ρ σ) = axial σ := by
  exact (Fintype.sum_equiv (site ρ) _ _ fun i => congrArg (fun b => -sign b) (read ρ σ i).symm).symm

def completeCell (X : Type) (h : ℝ) [Fintype X] [DecidableEq X] :=
  Flow.spin (fun _ : Edge X => 1) h

theorem same_h (h : ℝ) (σ τ : Spins X) :
    completeCell X h (config ρ σ) (config ρ τ) = completeCell X h σ τ := by
  simp only [completeCell,Flow.spin,Matrix.sub_apply,Matrix.neg_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,one_pow,one_mul,diagonal_apply,(config ρ).injective.eq_iff,
    same_charge]
  rw [← Fintype.sum_equiv (line ρ)
    (fun e => bond e recovery σ τ) _ (fun e => (edge_entry ρ e σ τ).symm)]

theorem same_heat (h b : ℝ) (σ τ : Spins X) :
    kernel (completeCell X h) b (config ρ σ) (config ρ τ) =
      kernel (completeCell X h) b σ τ :=
  root_permute (config ρ) (same_h ρ h) (spin_sym ..) (complete (spin_sym ..))
    (complete (spin_sym ..)) _ _ _

end EndTrace
end HH
