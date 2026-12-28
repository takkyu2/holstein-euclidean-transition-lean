module

public import Holstein.LensSeam

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ}
open EndTrace Bridge Bundle Transition
variable {V : Type} [Fintype V] [DecidableEq V] [NeZero N]
variable (R : Trial ρ₀) [NeZero R.m] (u : ℝ)
open Z8
variable (w : Picks R (Sites d L)) {i j : Sites d L}

def cellAt {m K : ℕ} (s : Basis (Index d m L) K) (i : Sites d L) : Basis (Fin m) K :=
  fun x => s (leg i x)

def test (w : Picks R (Sites d L)) (s t : Basis (Index d R.m L) R.K) : ℝ :=
  ∏ l, gate (w l) R.t (cellAt s l) (cellAt t l)

def amount (w : Picks R (Sites d L)) (i j : Sites d L) :=
  ∑ s, ∑ t, kernel (HH.ham R.K (wire d R.m L) R.t (field R.m R.t (atU R u)))
    R.time s t * (test R w s t * transferPair R.m R.K i j s t)

theorem exact_amount (p : Seed d N L R u) (e : i ≠ j) :
    (∑ f : Config d N L, waveField (dipole i j) f *
      ((tray R (u / slope R.D) f : ℂ) * measured R u w f)) =
      (↑((quantum R.D.s.2)⁻¹^2 * amount R u w i j):ℂ) := by
  simp only [measured,Sew.reading R _ _ (physical d R.m L),physical_exp R p.sizeL d,seam,← Complex.ofReal_div]
  rw [character_trace R p.sizeN (u/slope R.D) (only_one i j),packed_dipole R e]
  simp only [amount,Finset.mul_sum,Complex.ofReal_sum]
  refine Fintype.sum_equiv (Sew.change (arrange d R.m L)) _ _ fun s =>
    Fintype.sum_equiv (Sew.change (arrange d R.m L)) _ _ fun t => ?_
  have q : total (Sew.change (arrange d R.m L) s) = numberQ s :=
    (Fintype.sum_equiv (arrange d R.m L) _ _ fun v => by rw [change_here]).symm
  have f : test R w (Sew.change (arrange d R.m L) s) (Sew.change (arrange d R.m L) t) =
      checkSites R w s t := rfl
  rw [field_entry R p.hop,q,f]
  simp only [testHeat,of_apply,complexify,map_apply,rel_at,Matrix.smul_apply,smul_eq_mul,
    Complex.ofReal_mul]
  ring

theorem read_amount (p : Seed d N L R u) (e : i ≠ j) :
    response R u w i j N = ((quantum R.D.s.2)⁻¹^2 * amount R u w i j) / Period.Z R d L u := by
  have t := congrArg Complex.re (exact_amount R u w p e)
  simp only [graph_eq R u p.lo,← Complex.ofReal_mul,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,re_wave] at t
  rw [← t,response,Fintype.sum_prod_type,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [packet,← Finset.sum_mul,← Finset.mul_sum,Net.sum_ticket dust_pos,Sheet.fee]
  ring

end Lens
end HH
