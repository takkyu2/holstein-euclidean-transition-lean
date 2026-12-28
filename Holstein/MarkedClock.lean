module

public import Holstein.Draws

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {m k : ℕ} {h c b R : ℝ}
variable {z : Tape k} {a : Color}
variable {H x y r l : ℝ} {s : Cell.Spin} {f ℓ h₀ : ℕ → ℝ} {ρ : Color → ℝ}
variable {σ : Kinds k}

def label (r : Visit Unit) (x y : Fin m) : Visit (Fin m) :=
  {specify r x with y := (r.y.1,y)}

def actual (β : ℝ) (σ : Kinds k) (p : Draws m k) (z : Tape k) :=
  List.ofFn (fun j => label (scaleTime β z j) (p.1 j) (picks σ p j))

def sameOnly (σ : Kinds k) := ∀ j, σ j = false
instance (σ : Kinds k) : Decidable (sameOnly σ) := by unfold sameOnly;infer_instance

theorem same_times (β : ℝ) (p : Draws m k) (d : sameOnly σ) (z : Tape k) :
    actual β σ p z = schedule (scaleTime β z) p.1 := by
  unfold actual schedule
  congr 1
  funext j
  rw [picks,d j]
  rfl

theorem same_weight (m : ℕ) (d : sameOnly σ) : factor m σ = 1 := by simp [factor,boost,d _]

theorem Fits.actual_valid (u : Fits z) (p : Draws m k) (σ : Kinds k) (v : 0 < b) :
    ∀ r ∈ actual b σ p z, Visit.valid r := by
  intro r hr
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
  exact u.scaled v j

theorem actual_duration (β : ℝ) (σ : Kinds k) (p : Draws m k) (z : Tape k) :
    durationSpin (endTime β z) (actual β σ p z) = β := by
  rw [durationSpin,actual,List.map_ofFn];exact duration β z

theorem actual_delay (β : ℝ) (σ : Kinds k) (p : Draws m k) (z : Tape k) :
    adjust z + delays (actual β σ p z) = delaysOdd (actual β σ p z) := by
  rw [delays,delaysOdd,actual,List.map_ofFn,List.map_ofFn,adjust]
  exact sub_add_cancel _ _

theorem absent (d : ¬sameOnly σ) (β h b : ℝ) (B : TestOp m) (z : Tape k) (p : Draws m k) :
    reply h b B (actual β σ p z) = 0 := by
  unfold sameOnly at d
  push Not at d
  obtain ⟨j,u⟩ := d
  have e : σ j = true := Bool.eq_true_of_not_eq_false u
  refine disconnected _ _ _ (r:=label (scaleTime β z j) (p.1 j) (picks σ p j))
    (List.mem_ofFn.mpr ⟨j,rfl⟩) (Or.inl ?_)
  intro t
  have i : p.1 j = picks σ p j := congrArg (@Prod.snd Bool (Fin m)) t
  rw [picks,e] at i
  exact other_ne (p.1 j,p.2 j) i.symm

end T5
end HH
