module

public import Holstein.KeelReady

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L : ℕ} [NeZero L] [NeZero N]
    {j : d ≤ 3} {u v : ℝ} {S : Trial ρ₀} [NeZero S.m]
    {P : Wall.Dist (Tri.Config d N L)}
open scoped Classical

abbrev Effective (j : d ≤ 3) (N L : ℕ) [NeZero L] (S : Trial ρ₀) (v : ℝ) :=
  Scene j N L (level S.D.c) (temp S.D) (intensity (level S.D.c)) S v

abbrev Stable (j : d ≤ 3) (N L : ℕ) [NeZero L] [NeZero N] (S : Trial ρ₀)
    [NeZero S.m] (v : ℝ) (P : Wall.Dist (Tri.Config d N L)) :=
  Rich j N L (level S.D.c) (temp S.D) (intensity (level S.D.c)) S v P

omit [NeZero N] [NeZero S.m] in
theorem effective (j : d ≤ 3) (lo : 2 ≤ d) (l : 3 ≤ L) (e : 600 ≤ L)
    (n : 2*(S.m+1) < N) (t : 0 < S.t) (g : v ∈ zone (32*S.D.c)) (w : Atlas.Fits S.D)
    (f : Frost S.D.c) (p : Extra S) : Effective j N L S v := by
  refine ⟨lo,l,n,cold S.D w f,(temp_sq _).symm,fun a => ?_⟩
  obtain ⟨ε,x,u⟩ := p
  exact Bough.faithful j l e S lo t _ x (in_range S g a) (fun _ => rfl)
    _ (fun _ => rfl) (intensity_pos _) (intensity_le _) u

theorem stable (s : Effective j N L S v) (g : Frost S.D.c) (m : Marginal S v P)
    (r : Scarce ρ₀ S.D.c P) (M : Wall.Model (Sites d L) (Tri.Spin N)) (a : M.col = Prod.fst)
    (w : M.dirs = axes d L) (h : M.Sparse ∅ (S.D.c/10) P) : Stable j N L S v P :=
  ⟨s,intensity_pay _,g.1,s.interface m a w h g.1,m,r⟩

end Keel
end HH
