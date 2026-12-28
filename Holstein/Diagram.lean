module

public import Holstein.FactorPrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

open Tri Wall.Model
variable {d N L : ℕ} [NeZero L] {c : ℝ} {u : ℝ}

abbrev Activities (d N L : ℕ) := ℝ → Config d N L → Finset (Z8.Box d L) → ℝ

theorem axes_bound (v : d ≤ 3) (L : ℕ) [NeZero L] : (axes d L).card ≤ 3 := by
  rw [axes]
  exact card_image_le.trans (by simpa using v)

def grid (v : d ≤ 3) (L : ℕ) [NeZero L] := lattice (axes_bound v L)

structure Diagram (c : ℝ) (v : d ≤ 3) (w : Activities d N L) : Prop where
  gas : ∀ u ∈ zone (32*c), ∀ z, (grid v L).Light (w u z)
  change : ∀ u ∈ zone (32*c), ∀ t ∈ zone (32*c), ∀ z C,
    |w u z C - w t z C| ≤ Net.dilute^C.card * (tolerance c * |u-t|)
  bound : ∀ u ∈ zone (32*c), ∀ z y C, Same ((grid v L).halo C) z y → w u z C = w u y C
  half : ∀ u ∈ zone (32*c), ∀ z, w u (turn N ∘ z) = w u z
  exchange : ∀ u ∈ zone (32*c), ∀ z, w u (flip N ∘ z) = w u z
  shift : ∀ u ∈ zone (32*c), ∀ z g,
    Net.partition (w u (shiftSite g z)) univ = Net.partition (w u z) univ

def remainder (v : d ≤ 3) (w : Activities d N L) : Correction d N L :=
  fun u => localLog (grid v L) (w u)

variable {v : d ≤ 3} {w : Activities d N L}

theorem Diagram.small (a : Diagram c v w) : Tri.Small c (remainder v w) := by
  refine ⟨fun _ b => log_cap _ (a.gas _ b),
    fun _ b _ g => log_lip _ (a.gas _ b) (a.gas _ g)
      (mul_nonneg (exp_pos _).le (abs_nonneg _)) (a.change _ b _ g),?_,?_,
    fun _ b D _ _ => log_collar D (axes_bound v L) (a.gas _ b) (a.bound _ b)⟩
  · intro x j z
    unfold remainder localLog average
    exact congrArg (· / size (Z8.Box d L)) (sum_congr rfl fun i _ =>
      congrArg (fun k => Net.price k i ((grid v L).order i)) (a.half x j (shiftSite (-i) z)))
  · intro x j z
    unfold remainder localLog average
    exact congrArg (· / size (Z8.Box d L)) (sum_congr rfl fun i _ =>
      congrArg (fun k => Net.price k i ((grid v L).order i)) (a.exchange x j (shiftSite (-i) z)))

theorem Diagram.sum (a : Diagram c v w) (s : u ∈ zone (32*c)) (z : Config d N L) :
    ∑ i, remainder v w u (shiftSite i z) = log (Net.partition (w u z) univ) := by
  refine reassemble _ _ _ fun g => ?_
  rw [← a.shift u s z g]
  exact (grid v L).series (a.gas _ s _)

end Gas
end HH
