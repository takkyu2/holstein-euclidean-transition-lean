module

public import Holstein.WallFreeze
public import Holstein.PinPrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {B E : Finset (V × V)} {i j : V} {e : V × V}
variable [Fintype S] {δ K R η κ : ℝ} {r : Equiv.Perm S} {p : Dist (V → S)} {P : (V → S) → Prop}

theorem meets_payment (h : M.Control K R η r) (s : M.Strong K R δ η κ)
    (l : 0 ≤ δ) (f : V → V) (labels : V → Color)
    (t : ∃ x, P x) (w : ∀ x, P x → M.Painted f labels x)
    (q : ∀ i, M.Concentrated (patch f i) (labels i) δ (boltz (M.energy univ) P t))
    (g : Function.Surjective M.col) :
    normZ (M.energy univ) P ≤ normZ (M.energy univ) (fun _ => True) *
      exp (-((M.seam f).card:ℝ)*κ) := by
  let p := boltz (M.energy univ) P t
  have a (i : V) : M.payoff (patch f i) p ≤
      (patch f i).card * M.pressure + tax K R δ η (labels i) * M.area (patch f i) := by
    obtain ⟨z,b⟩ := M.maximizer (g (labels i)) l
    exact (M.region_upper h b (q i)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (M.true_price b) (by positivity)) le_rfl)
  have j := sum_le_sum (s:=univ) fun i _ => a i
  rw [sum_add_distrib,← sum_mul,patch_card] at j
  have c : (∑ i, tax K R δ η (labels i)*M.area (patch f i)) + (M.seam f).card*κ ≤
      p.avg (fun x => ∑ e ∈ M.seam f, M.expense x e) :=
    p.below fun x u => M.painted_cost s (w x ((supported _ t x).mp u))
  have b := (M.split_payoff f p).trans j
  have v : M.payoff univ p = log (normZ (M.energy univ) P) := by
    simpa only [payoff,info,cyl_full,p] using boltz_exact (M.energy univ) t
  rw [v,pressure,mul_div_cancel₀ _ (size_pos _).ne'] at b
  obtain ⟨x,hx⟩ := t
  have n : ∃ _ : V → S, True := ⟨x,trivial⟩
  have u := normZ_pos (M.energy univ) n
  apply (Real.log_le_log_iff (normZ_pos _ ⟨x,hx⟩) (mul_pos u (exp_pos _))).mp
  rw [log_mul u.ne' (exp_pos _).ne',log_exp]
  linarith only [b,c]

end Wall.Model
end HH
