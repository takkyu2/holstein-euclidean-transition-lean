module

public import Holstein.RelayArc

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Relay

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {m : ℕ}
    (D : Book ρ₀) (a : V → Color) (θ : V → ℝ)


def transform (b : Bool) (q : Point) : Point :=
  if b then q else ((-q.2.1,q.2.2),(-q.1.1,q.1.2))

def azimuth (b : Bool) (θ φ : ℝ) := if b then θ-φ else θ+φ

def edgePay (D : Book ρ₀) (a : V → Color) (θ : V → ℝ) (e : Arc V) :=
  e.amp^2 *
    (sideEnergy (peak D (a e.src)).2 (transform e.direct (peak D (a e.dst))).1 D.c
      (azimuth e.direct (θ e.src) (θ e.dst)) +
     sideEnergy (peak D (a e.src)).1 (transform e.direct (peak D (a e.dst))).2 D.c
      (azimuth e.direct (θ e.src) (θ e.dst)))

theorem transformed (q : Point) (b g s r : Bool) :
    symbol (chip b g,chip b s,chip b r) q =
      symbol (!g,!s,!r) (transform b q) := by
  cases b <;> cases g <;> cases s <;> cases r <;> simp [symbol,pick,chip,transform,sign]

theorem two_waves (θ φ : ℝ) (b g s r : Bool) :
    wave θ (-grade (g,s,r)) * wave φ (-grade (chip b g,chip b s,chip b r)) =
      pairPhase (azimuth b θ φ) s r := by
  rw [wave,wave,← Complex.exp_add,pairPhase]
  congr 1
  cases b <;> cases s <;> cases r <;> norm_num [grade,chip,azimuth,sign] <;> ring

omit [Fintype V] [DecidableEq V] in
theorem orientation (e : Arc V) (g s r : Bool) :
    signal D (a e.src) (θ e.src) (g,s,r) *
      signal D (a e.dst) (θ e.dst) (partner e (g,s,r)) =
    coefficient (peak D (a e.src)) (transform e.direct (peak D (a e.dst)))
      (azimuth e.direct (θ e.src) (θ e.dst)) g s r := by
  rw [signal,signal,partner,mul_mul_mul_comm,two_waves,transformed,coefficient,Complex.ofReal_mul]

omit [Fintype V] [DecidableEq V] in
theorem ordinary (e : Arc V) (h : e.direct = true) :
    edgePay D a θ e = e.amp^2 * leading D.c D.x D.y D.s (θ e.src-θ e.dst)
      (Port.face ρ₀ (a e.src)) (Port.face ρ₀ (a e.dst)) := by
  have z := Bridge.Z11 D.c D.x D.y D.s (θ e.src-θ e.dst)
      (Port.face ρ₀ (a e.src)) (Port.face ρ₀ (a e.dst))
  rw [two_orientations,Complex.ofReal_inj] at z
  simp only [edgePay,h,transform,azimuth,↓reduceIte,peak,z]

end Relay
end HH
