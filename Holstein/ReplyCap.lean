module

public import Holstein.GateLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {X : Type} [Fintype X] [DecidableEq X]

variable {m k : ℕ} {z : List (Visit X)} {h c b R : ℝ} {M : Op (Spins X)}

theorem reply_unit (h : ℝ) (hb : 0 ≤ b) (p : Bnd M 1) (v : ∀ r ∈ z, Visit.valid r) :
    ‖reply h b M z‖ ≤ 1 := by
  let f (r : Visit X) := (r.dt,spinUnit r.x r.y r.s r.r r.u r.v)
  have e : ∀ x ∈ z.map f, 0 ≤ x.1 ∧ Bnd x.2 1 := by
    intro x hx
    obtain ⟨r,t,rfl⟩ := List.mem_map.mp hx
    exact ⟨(v r t).1.le,spinUnit_bound r⟩
  have u := real_holder (spin_sym (fun _ : Edge X => 1) h) (complete (spin_sym ..)) M b hb p (z.map f) e
  simp only [realWord,List.map_map] at u
  have i : reply h b M z = ((prefactor z * trace (kernel (completeCell X h) b * M *
      (z.map (insertSpin (fun _ => 1) h)).prod) /
      Z (completeCell X h) (frame (completeCell X h)) (durationSpin b z) : ℝ):ℂ) := by
    rw [reply,normObservable,prefactor,← Complex.ofReal_mul,← mul_div_assoc,observable,
      ← mul_assoc];rfl
  rw [i,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (Z_pos ..),div_le_iff₀ (Z_pos ..),
    one_mul,abs_mul,abs_of_pos (prefactor_le v).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (prefactor_le v).2).trans u

theorem reply_bound (h : ℝ) (hb : 0 ≤ b) {C : ℝ} (g : 0 < C) (p : Bnd M C)
    (v : ∀ r ∈ z, Visit.valid r) : ‖reply h b M z‖ ≤ C := by
  have r := reply_unit h hb (qualify_scaled g p) v
  rw [reply_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr g),
    inv_mul_le_iff₀ g,mul_one] at r
  exact r

theorem color_bound [Nonempty X] (h : ℝ) (hb : 0 ≤ b) (r : 1/3 < R) (a : Color)
    (v : ∀ y ∈ z, Visit.valid y) : ‖reply h b (insertColor X R a) z‖ ≤ 6^z.length := by
  rw [chosen]
  split
  · exact (reply_bound h hb (by positivity) (band_bound X r a (flux z)) v).trans
      (pow_le_pow_right₀ (by norm_num) (flux_size z))
  rw [norm_zero];positivity

def value {m k : ℕ} (h b R : ℝ) (a : Color) (z : Fin k → Visit Unit)
    (x : Fin k → Fin m) := reply h b (insertColor (Fin m) R a) (schedule z x)

theorem stable (m : ℕ) (h b R : ℝ) (a : Color) (z : Fin k → Visit Unit) :
    Mark.Symmetric (value (m:=m) h b R a z) := by
  intro p x
  have u := symmetry h b (fixed_color m R a) z p x
  have t : delaysOdd (schedule z (p ∘ x)) = delaysOdd (schedule z x) := by
    rw [rearrange,delaysOdd,delaysOdd,List.map_map];rfl
  rw [value,value,reply,reply,t,show normObservable h b (insertColor (Fin m) R a)
    (schedule z (p ∘ x)) = _ from u]
  rfl

theorem stable_bound [NeZero m] (h : ℝ) (hb : 0 ≤ b) (r : 1/3 < R) (a : Color)
    {z : Fin k → Visit Unit} (v : ∀ j, (z j).valid) (x : Fin k → Fin m) :
    ‖value h b R a z x‖ ≤ 6^k := by
  simpa only [value,schedule,List.length_ofFn] using color_bound h hb r a (schedule_valid v x)

end T5
end HH
