module

public import Holstein.ColorCov

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {X : Type} [Fintype X] [DecidableEq X]

variable {m k : ℕ} {z : List (Visit X)} {h c b R : ℝ} {M : Op (Spins X)}

def reply (h b : ℝ) (M : Op (Spins X)) (z : List (Visit X)) : ℂ :=
  (exp (delaysOdd z/8):ℂ) * normObservable h b M z

def prefactor (z : List (Visit X)) := exp (delaysOdd z/8) * weights z

omit [Fintype X] [DecidableEq X] in
theorem prefactor_le (v : ∀ r ∈ z, Visit.valid r) : 0 < prefactor z ∧ prefactor z ≤ 1 := by
  induction z with
  | nil => simp [prefactor,delaysOdd,weights]
  | cons r z ih =>
    have j := (v r (List.mem_cons_self ..)).2.2
    obtain ⟨a,b⟩ := EndTrace.amp_bound r.s r.r j
    obtain ⟨c,d⟩ := ih (fun i hi => v i (List.mem_cons_of_mem _ hi))
    have f : prefactor (r::z) = exp (r.lag/8)*exactAmp r.s r.r r.lag*prefactor z := by
      simp only [prefactor,delaysOdd,weights,List.map_cons,List.sum_cons,List.prod_cons,
        add_div,exp_add];ring
    rw [f]
    refine ⟨mul_pos (mul_pos (exp_pos _) a) c, (mul_le_of_le_one_left c.le ?_).trans d⟩
    exact (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans
      (by rw [← exp_add,exp_le_one_iff];linarith)

theorem reply_zero [Nonempty X] (h b : ℝ) (z : List (Visit X))
    {l : ℤ} (d : l ≠ flux z) (k : Shifts M l) : reply h b M z = 0 := by
  have i := ((cell_neutral (X:=X) h b).mul k).mul (event_charge h z)
  unfold flux at d
  have w := trace_vanish i (by omega)
  unfold completeCell at w
  rw [reply,normObservable,observable,w,mul_zero,zero_div,Complex.ofReal_zero,mul_zero]

theorem reply_sum (h b : ℝ) (z : List (Visit X)) (s : Finset ℤ) (D : ℤ → Op (Spins X)) :
    reply h b (∑ k ∈ s, D k) z = ∑ k ∈ s, reply h b (D k) z := by
  simp only [reply,normObservable,observable,Finset.mul_sum,Finset.sum_mul,trace_sum,
    Finset.sum_div,Complex.ofReal_sum]

theorem chosen [Nonempty X] (R h b : ℝ) (a : Color) (z : List (Visit X)) :
    reply h b (insertColor X R a) z =
    if flux z ∈ modes (Fintype.card X) then reply h b (Phase.term X R a (flux z)) z else 0 :=
  Phase.select (fun M => reply h b M z) _ _ (term_shift X R a)
    (fun _ d q => reply_zero h b z d q) (reply_sum h b z _ _)

theorem disconnected (h b : ℝ) (M : Op (Spins X)) {r : Visit X} (u : r ∈ z)
    (e : r.x ≠ r.y ∨ r.u ≠ r.v) : reply h b M z = 0 := by
  have t : insertSpin (fun _ => 1) h r = 0 := by
    have w : ¬ (r.x = r.y ∧ r.v = r.u) :=
      fun k => e.elim (fun i => i k.1) (fun i => i k.2.symm)
    simp [insertSpin,spinUnit,w]
  have v : (0:Op (Spins X)) ∈ z.map (insertSpin (fun _ => 1) h) := List.mem_map.mpr ⟨_,u,t⟩
  rw [reply,normObservable,observable,List.prod_eq_zero v,mul_zero,trace_zero,mul_zero,
    zero_div,Complex.ofReal_zero,mul_zero]

theorem reply_smul (h b C : ℝ) (M : Op (Spins X)) (z : List (Visit X)) :
    reply h b (C • M) z = (C:ℂ)*reply h b M z := by
  simp only [reply,normObservable,observable,mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul,
    Complex.ofReal_div,Complex.ofReal_mul];ring

end T5
end HH
