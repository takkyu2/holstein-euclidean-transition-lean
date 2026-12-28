module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The full Hubbard–Holstein oscillator and grand canonical ensembles

The on-site repulsion, phonon spacing, and electron–phonon coupling all equal
one. Density denotes excess above one electron per site, formulated directly in
the charge-conditional displaced oscillator basis without phonon truncation.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace HH

open Matrix

/-- Displaced number states. The recurrence is application of b† − 1
in the unnormalised occupation basis. The first index is the input. -/
def pol : ℕ → ℕ → ℝ
  | 0, _ => 1
  | j+1, n => (n : ℝ) * pol j (n-1) - pol j n

/-- Matrix of the unit displacement between two full oscillators.
The sign flag selects the reflected displacement. -/
def shift (neg : Bool) (j n : ℕ) : ℝ :=
  (if neg then (-1 : ℝ) ^ (j+n) else 1) * pol j n *
    Real.exp (-(1:ℝ)/2) / (Real.sqrt j.factorial * Real.sqrt n.factorial)

/-- Bare electron pair between the displaced double and empty states.
The intermediate phonon sum is unrestricted even on a finite trial space. -/
def pairW (j k : ℕ) : ℝ := ∑' n, shift true j n * shift false k n

def Δ : ℝ := Real.exp 2
def J : ℝ := Real.exp (-2) * (1 - Real.exp (-2)) / 2
def amp (s : Bool) (i j : ℕ) := shift s 0 i * shift (!s) 0 j
def prop (s t : Bool) (p : ℕ × ℕ) :=
  amp s p.1 p.2 * amp t p.1 p.2 / (1 + (p.1:ℝ) + p.2)

abbrev Op (I : Type) := Matrix I I ℝ
abbrev Vec (I : Type) := I → ℝ

def mass {I : Type} [Fintype I] (u : Vec I) := ∑ i, (u i)^2
def ev {I : Type} [Fintype I] (u : Vec I) (A : Op I) := u ⬝ᵥ (A *ᵥ u)

/-- Insert a matrix on specified coordinates, leaving the remaining
occupation numbers unchanged. -/
def embed {I U : Type} [DecidableEq I] (get : I → U) (put : I → U → I)
    (A : Op U) : Op I :=
  Matrix.of fun i j => if put i (get j) = j then A (get i) (get j) else 0

abbrev Site (I : Type) := Bool × I
abbrev Edge (I : Type) := I × I
abbrev Conf (I U : Type) := Site I → U
def left {I : Type} (e : Edge I) : Site I := (false,e.1)
def right {I : Type} (e : Edge I) : Site I := (true,e.2)
def view {I U : Type} (e : Edge I) (s : Conf I U) := (s (left e),s (right e))
def put {I U : Type} [DecidableEq I] (e : Edge I) (s : Conf I U) (a : U × U) :=
  Function.update (Function.update s (left e) a.1) (right e) a.2
def bond {I U : Type} [Fintype I] [DecidableEq I] [DecidableEq U] (e : Edge I)
    (A : Op (U × U)) : Op (Conf I U) := embed (view e) (put e) A
def loc {I U : Type} [Fintype I] [DecidableEq I] [DecidableEq U] (x : Site I)
    (A : Op U) : Op (Conf I U) :=
  embed (fun s => s x) (fun s a => Function.update s x a) A
def tensor {U V : Type} (A : Op U) (B : Op V) : Op (U × V) :=
  Matrix.of fun x y => A x.1 y.1 * B x.2 y.2
def unitM {U : Type} [DecidableEq U] (i j : U) : Op U :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

abbrev Ph (K : ℕ) := Fin (K+1)
def disp (K : ℕ) (s : Bool) : Op (Ph K) :=
  Matrix.of fun n j => shift s j n
def bare (K : ℕ) : Op (Ph K) := Matrix.of fun k j => pairW j k

/-- First bit marks odd electron number. The second distinguishes
empty/double in the even block and spin up/down in the odd block. -/
abbrev Label := Bool × Bool
abbrev Ion (K : ℕ) := Label × Ph K
abbrev Duo (K : ℕ) := Ion K × Ion K

def sign (b : Bool) : ℝ := if b then -1 else 1
def charge {K : ℕ} (a : Ion K) : ℝ := if a.1.1 then 0 else -sign a.1.2
def atom {K : ℕ} (a : Ion K) : ℝ := (a.2.val:ℝ) + (if a.1.1 then 1/2 else 0)
def vac {K : ℕ} (s : Bool) : Ion K := ((false,s),0)

/-- A change from an even site to a singly occupied one. -/
def ionize (K : ℕ) (s u : Bool) :=
  tensor (unitM (true,u) (false,s)) (disp K s)

/-- Singlet and mixed-parity channels, in site-major, spin-up-first CAR order. -/
def channel (K : ℕ) (s u : Bool) : Op (Duo K) :=
  sign u • tensor (ionize K s u) (ionize K (!s) (!u)) +
  sign s • tensor (ionize K s u) (ionize K s u)ᵀ

def hop (K : ℕ) : Op (Duo K) :=
  ∑ s : Bool, ∑ u : Bool, (channel K s u + (channel K s u)ᵀ)
def pairOp (K : ℕ) : Op (Ion K) :=
  tensor (unitM (false,false) (false,true)) (bare K)

/-- Jordan–Wigner order is increasing on the left and decreasing on
the right. Both sites' tails lie strictly between the endpoints. -/
def rank {I : Type} [Fintype I] (i : I) : ℕ := (Fintype.equivFin I i).val

def string {I : Type} [Fintype I] {K : ℕ} (e : Edge I) (s : Conf I (Ion K)) : ℝ :=
  (∏ i, if rank e.1 < rank i then sign (s (false,i)).1.1 else 1) *
  (∏ i, if rank e.2 < rank i then sign (s (true,i)).1.1 else 1)

def JW {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} (e : Edge I)
    (A : Op (Duo K)) : Op (Conf I (Ion K)) :=
  diagonal (string e) * bond e A

abbrev Basis (I : Type) (K : ℕ) := Conf I (Ion K)
def total {I : Type} [Fintype I] {K : ℕ} (s : Basis I K) := ∑ x, charge (s x)
def energy {I : Type} [Fintype I] {K : ℕ} (s : Basis I K) := ∑ x, atom (s x)

def kinetic {I : Type} [Fintype I] [DecidableEq I] (K : ℕ) (w : Edge I → ℝ) :=
  ∑ e, w e • JW e (hop K)

def ham {I : Type} [Fintype I] [DecidableEq I] (K : ℕ)
    (w : Edge I → ℝ) (t μ : ℝ) : Op (Basis I K) :=
  diagonal energy - t • kinetic K w - μ • diagonal total

def size (I : Type) [Fintype I] : ℝ := Fintype.card I

/-- Sum of the weights incident to any vertex, on either side. -/
def Rows {I : Type} [Fintype I] (w : Edge I → ℝ) (D : ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ (∀ i, ∑ j, w (i,j) ≤ D) ∧ (∀ j, ∑ i, w (i,j) ≤ D)

def Budget {I : Type} [Fintype I] (w : Edge I → ℝ) (D : ℝ) : Prop :=
  1 ≤ D ∧ Rows w D ∧ Rows (fun e => w e ^ 2) D

def avg {I : Type} [Fintype I] (f : I → ℝ) := (∑ i, f i) / size I

def mean {X : Type} [Fintype X] (u : Vec X) (f : X → ℝ) := ∑ x, f x * u x ^ 2

def sublattice {X : Type} [Fintype X] {K : ℕ} (a : Bool) (s : Basis X K) :=
  avg fun i => charge (s (a,i))

def density {X : Type} [Fintype X] {K : ℕ} (s : Basis X K) :=
  (sublattice false s + sublattice true s)/2

def stagger {X : Type} [Fintype X] {K : ℕ} (s : Basis X K) :=
  (sublattice false s - sublattice true s)/2

def Sector {X : Type} [Fintype X] {K : ℕ} (u : Vec (Basis X K)) (d : ℝ) : Prop :=
  ∀ s, u s ≠ 0 → density s = d

def CDW {X : Type} [Fintype X] [DecidableEq X] {K : ℕ} (u : Vec (Basis X K)) :=
  mean u (fun s => stagger s ^ 2)

def SC {X : Type} [Fintype X] [DecidableEq X] {K : ℕ} (u : Vec (Basis X K)) :=
  mass (fun s => avg fun x : Site X => (loc x (pairOp K) *ᵥ u) s)

abbrev Wave (X : Type) := (Site X → Label × ℕ) → ℝ
def number {X : Type} {K : ℕ} (s : Basis X K) (i : Site X) :=
  ((s i).1,(s i).2.val)
def part {X : Type} (K : ℕ) (v : Wave X) : Vec (Basis X K) :=
  fun s => v (number s)

def spread {Y Z : Type} (e : Y → Z) (v : Vec Y) : Vec Z :=
  Function.extend e v (fun _ => 0)
def extendWave {X : Type} {K : ℕ} (v : Vec (Basis X K)) : Wave X := spread number v

def vol (X : Type) [Fintype X] := 2 * size X
def groundE {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (t μ : ℝ) :=
  ⨅ K : ℕ, sInf {e : ℝ | ∃ u : Vec (Basis X K), mass u = 1 ∧ ev u (ham K w t μ) = e}
def pressure {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (t μ : ℝ) :=
  -groundE w t μ / vol X

def Full {X : Type} [Fintype X] [DecidableEq X] (ψ : Wave X) : Prop :=
  Tendsto (fun K => mass (part K ψ)) atTop (𝓝 1)

def InSector {X : Type} [Fintype X] (ψ : Wave X) (d : ℝ) : Prop :=
  ∀ K, Sector (part K ψ) d

def Ground {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (t μ : ℝ)
    (ψ : Wave X) (d : ℝ) : Prop :=
  Full ψ ∧ InSector ψ d ∧
    Tendsto (fun K => ev (part K ψ) (ham K w t μ)) atTop (𝓝 (groundE w t μ))

def Eigen {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (t μ : ℝ)
    (ψ : Wave X) : Prop :=
  ∀ s, Tendsto (fun K => Function.extend number (ham K w t μ *ᵥ part K ψ)
    (fun _ => 0) s) atTop (𝓝 (groundE w t μ * ψ s))

def phononCost {X : Type} [Fintype X] (s : Site X → Label × ℕ) :=
  ∑ x, (((s x).2 : ℝ) + (if (s x).1.1 then 1/2 else 0))
def Domain {X : Type} [Fintype X] (ψ : Wave X) : Prop :=
  Summable fun s => (phononCost s * ψ s)^2

def chargeOrder {X : Type} [Fintype X] [DecidableEq X] (ψ : Wave X) :=
  limUnder atTop fun K => CDW (part K ψ)
def pairOrder {X : Type} [Fintype X] [DecidableEq X] (ψ : Wave X) :=
  limUnder atTop fun K => SC (part K ψ)

def annihilator (u : Bool) : Op Label :=
  unitM (false,false) (true,u) + sign u • unitM (true,!u) (false,true)
def occupation (u : Bool) (x : Label) : ℝ :=
  if (if x.1 then x.2 == u else x.2) then 1 else 0
def numberWave {K : ℕ} (x : Ion K) (n : ℕ) : ℝ :=
  if x.1.1 then (if n = x.2.val then 1 else 0) else shift x.1.2 x.2.val n
def electronOp (K : ℕ) (A : Op Label) : Op (Ion K) :=
  of fun x y => A x.1 y.1 * ∑' n, numberWave x n * numberWave y n

def atomicAction {K : ℕ} (x : Ion K) (n : ℕ) :=
  ((n:ℝ)+(occupation false x.1-1/2)*(occupation true x.1-1/2)+3/4) * numberWave x n +
  charge x * (Real.sqrt (↑(n+1) : ℝ)*numberWave x (n+1) +
    Real.sqrt (n:ℝ)*numberWave x (n-1))

def directed (K : ℕ) (u : Bool) : Op (Duo K) :=
  let A := electronOp K (annihilator u)
  tensor (Aᵀ * diagonal (fun x => sign x.1.1)) A

def Microscopic : Prop :=
  (∀ u v, annihilator u * annihilator v + annihilator v * annihilator u = 0 ∧
    annihilator u * (annihilator v)ᵀ + (annihilator v)ᵀ * annihilator u =
      if u = v then 1 else 0) ∧
  (∀ u, (annihilator u)ᵀ * annihilator u = diagonal (occupation u)) ∧
  (∀ s j k, HasSum (fun n => shift s j n * shift s k n) (if j = k then (1:ℝ) else 0) ∧
    HasSum (fun n => shift s n j * shift s n k) (if j = k then (1:ℝ) else 0)) ∧
  (∀ K (x : Ion K), charge x = occupation false x.1 + occupation true x.1 - 1 ∧
    ∀ n, atomicAction x n = atom x * numberWave x n) ∧
  (∀ K, electronOp K (annihilator true * annihilator false) = pairOp K ∧
    hop K = ∑ u : Bool, (directed K u + (directed K u)ᵀ)) ∧
  pairW 0 0 = Real.exp (-2) ∧ 0 < J ∧ 1 < Δ ∧
  ∀ s t, HasSum (prop s t) (if s = t then Δ * J else J)

def Variational : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (w : Edge X → ℝ) (D t μ : ℝ),
    Budget w D → (∃ ψ d, Ground w t μ ψ d) ∧
    (∀ ψ, Full ψ → HasSum (fun s => ψ s ^ 2) 1 ∧
      Tendsto (fun K => CDW (part K ψ)) atTop (𝓝 (chargeOrder ψ)) ∧
      Tendsto (fun K => SC (part K ψ)) atTop (𝓝 (pairOrder ψ)) ∧
      ∀ E, Tendsto (fun K => ev (part K ψ) (ham K w t μ)) atTop (𝓝 E) → groundE w t μ ≤ E) ∧
    (∀ ψ d, Ground w t μ ψ d → Domain ψ ∧ Eigen w t μ ψ) ∧
    ∀ K (u v : Vec (Basis X K)), mass u + mass v = 1 →
      groundE w t μ ≤ ev u (ham K w t μ) + ev v (ham K w t μ)

def before {X : Type} [Fintype X] (x y : Site X) : Bool :=
  if x.1 then y.1 && decide (rank y.2 < rank x.2)
  else y.1 || decide (rank x.2 < rank y.2)
def prefixSign {X : Type} [Fintype X] (x : Site X) (s : Conf X Label) : ℝ :=
  ∏ y, if before y x then sign (s y).1 else 1
def fermion {X : Type} [Fintype X] [DecidableEq X] (x : Site X) (u : Bool) :=
  loc x (annihilator u) * diagonal (prefixSign x)

def labels {X : Type} {K : ℕ} (s : Basis X K) : Conf X Label := fun i => (s i).1
def dressed {X : Type} [Fintype X] (K : ℕ) (A : Op (Conf X Label)) : Op (Basis X K) :=
  of fun s t => A (labels s) (labels t) *
    ∏ i, ∑' n, numberWave (s i) n * numberWave (t i) n

def transfer {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) :=
  ∑ e, w e • ∑ u : Bool, ((fermion (left e) u)ᵀ * fermion (right e) u +
    (fermion (right e) u)ᵀ * fermion (left e) u)
def excess (X : Type) [Fintype X] [DecidableEq X] :=
  ∑ x : Site X, ((fermion x false)ᵀ * fermion x false + (fermion x true)ᵀ * fermion x true - 1)

def LatticeCAR : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X],
    (∀ (x y : Site X) u v, fermion x u * fermion y v + fermion y v * fermion x u = 0 ∧
      fermion x u * (fermion y v)ᵀ + (fermion y v)ᵀ * fermion x u =
        if x = y ∧ u = v then 1 else 0) ∧
    (∀ (x : Site X) K, dressed K (fermion x true * fermion x false) = loc x (pairOp K)) ∧
    (∀ K, dressed K (excess X) = diagonal total) ∧
    ∀ (w : Edge X → ℝ) (K : ℕ) t μ, ham K w t μ =
      diagonal energy - t • dressed K (transfer w) - μ • dressed K (excess X)

def probe {X : Type} [Fintype X] [DecidableEq X] (b : Bool) (x : Site X)
    (K : ℕ) : Op (Basis X K) :=
  if b then loc x (pairOp K) else diagonal fun s => sign x.1 * charge (s x)
def correlation {X : Type} [Fintype X] [DecidableEq X] {K : ℕ} (b : Bool)
    (u : Vec (Basis X K)) (x y : Site X) :=
  (probe b x K *ᵥ u) ⬝ᵥ (probe b y K *ᵥ u)

def OrderMatrix {X : Type} [Fintype X] (a : ℝ) (M : Op (Site X)) :=
  Mᵀ = M ∧ (∀ x y, |M x y| ≤ 1) ∧ (∀ v, 0 ≤ ev v M) ∧
  (avg fun x => avg fun y => M x y) = a ∧
  ∃ r : ℝ, ∃ u, mass u = 1 ∧ M *ᵥ u = r • u ∧ a * vol X ≤ r

def WaveOrder : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (ψ : Wave X), Full ψ →
    ∀ b : Bool, ∃ M : Op (Site X),
      OrderMatrix (if b then pairOrder ψ else chargeOrder ψ) M ∧
      ∀ x y, Tendsto (fun k => correlation b (part k ψ) x y) atTop (𝓝 (M x y))

def adjacent {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (x : Site X) :=
  insert x (if x.1 then ({i | 0 < w (i,x.2)} : Finset X).image (Prod.mk false)
    else ({j | 0 < w (x.2,j)} : Finset X).image (Prod.mk true))

def ball {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (x : Site X) :
    ℕ → Finset (Site X)
  | 0 => {x}
  | r+1 => (ball w x r).biUnion (adjacent w)

def farCount {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (M : Op (Site X))
    (r : ℕ) (s : ℝ) := ∑ x, (#{y | y ∉ ball w x r ∧ s/2 ≤ M x y} : ℝ)

def FarOrder : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (w : Edge X → ℝ) (B : ℝ), 0 ≤ B →
    (∀ i, (#{j | 0 < w (i,j)} : ℝ) ≤ B) → (∀ j, (#{i | 0 < w (i,j)} : ℝ) ≤ B) →
    ∀ a (M : Op (Site X)), OrderMatrix a M → ∀ r : ℕ, ∀ s : ℝ, 0 < s → s ≤ a →
      4*(1+B)^r ≤ s * vol X → s/4 * vol X^2 ≤ farCount w M r s

namespace Heat
open Real

def Ortho {Y : Type} [Fintype Y] [DecidableEq Y] (U : Op Y) :=
  ∀ i j, U i ⬝ᵥ U j = if i = j then 1 else 0

def Resolves {Y : Type} [Fintype Y] [DecidableEq Y] (A U : Op Y) :=
  Ortho U ∧ ∀ i, A *ᵥ U i = (ev (U i) A) • U i

def Frame {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    (w : Edge X → ℝ) (t : ℝ) (U : Op (Basis X K)) :=
  Resolves (ham K w t 0) U ∧ ∀ i, Sector (U i) (density i)

def weight {Y : Type} [Fintype Y] (A U : Op Y) (β : ℝ) (i : Y) : ℝ :=
  Real.exp (-β * ev (U i) A)
def Z {Y : Type} [Fintype Y] (A U : Op Y) (β : ℝ) := ∑ i, weight A U β i
def prob {Y : Type} [Fintype Y] (A U : Op Y) (β : ℝ) (i : Y) := weight A U β i / Z A U β
def average {Y : Type} [Fintype Y] (A U : Op Y) (β : ℝ) (f : Y → ℝ) :=
  ∑ i, prob A U β i * f i

def partition {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (t μ β : ℝ) :=
  sSup {a : ℝ | ∃ (K : ℕ) (U : Op (Basis X K)), Frame w t U ∧ Z (ham K w t μ) U β = a}

def free {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (t β μ : ℝ) :=
  Real.log (partition w t μ β) / (β * vol X)

def Gibbs {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ)
    (t β μ d C S : ℝ) : Prop :=
  0 < partition w t μ β ∧ ∀ R : ∀ k, Op (Basis X k), (∀ k, Frame w t (R k)) →
    Tendsto (fun k => Z (ham k w t μ) (R k) β) atTop (𝓝 (partition w t μ β)) ∧
    Tendsto (fun k => average (ham k w t μ) (R k) β density) atTop (𝓝 d) ∧
    Tendsto (fun k => average (ham k w t μ) (R k) β (fun i => CDW (R k i))) atTop (𝓝 C) ∧
    Tendsto (fun k => average (ham k w t μ) (R k) β (fun i => SC (R k i))) atTop (𝓝 S)

def hotCorrelation {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    (w : Edge X → ℝ) (t β μ : ℝ) (U : Op (Basis X K)) (b : Bool) : Op (Site X) :=
  of fun x y => average (ham K w t μ) U β fun i => correlation b (U i) x y

def ThermalValidity : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (w : Edge X → ℝ)
    (D t β μ : ℝ), Budget w D → 1 ≤ β →
    (∀ K, ∃ U : Op (Basis X K), Frame w t U ∧ ∀ x, Resolves (ham K w t x) U) ∧
    (0 ≤ free w t β μ - pressure w t μ ∧
      free w t β μ - pressure w t μ ≤ (2*(8*D*|t|+|μ|)+8)/β) ∧
    ∃ d C S, Gibbs w t β μ d C S ∧
      (∀ d' C' S', Gibbs w t β μ d' C' S' → d = d' ∧ C = C' ∧ S = S') ∧
      (∀ R : ∀ k, Op (Basis X k), (∀ k, Frame w t (R k)) →
        Tendsto (fun k => average (ham k w t μ) (R k) β
          (fun i => pairOrder (extendWave (R k i)))) atTop (𝓝 S)) ∧
      ∀ b : Bool, ∃ M : Op (Site X), OrderMatrix (if b then S else C) M ∧
        ∀ R : ∀ k, Op (Basis X k), (∀ k, Frame w t (R k)) → ∀ x y,
          Tendsto (fun k => hotCorrelation w t β μ (R k) b x y) atTop (𝓝 (M x y))

def charges (X : Type) [Fintype X] [DecidableEq X] :=
  (univ : Finset (Basis X 0)).image density

def blockZ {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    (w : Edge X → ℝ) (t μ β : ℝ) (U : Op (Basis X K)) (q : ℝ) :=
  ∑ i, if density i = q then weight (ham K w t μ) U β i else 0

def canonZ {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ)
    (t μ β q : ℝ) := sSup {a : ℝ | ∃ (K : ℕ) (U : Op (Basis X K)),
      Frame w t U ∧ blockZ w t μ β U q = a}

def moment {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ)
    (t β μ : ℝ) (f : ℝ → ℝ) :=
  (∑ q ∈ charges X, canonZ w t μ β q * f q) / partition w t μ β

def meanCharge {X : Type} [Fintype X] [DecidableEq X]
    (w : Edge X → ℝ) (t β μ : ℝ) := moment w t β μ id

def fluctuation {X : Type} [Fintype X] [DecidableEq X]
    (w : Edge X → ℝ) (t β μ : ℝ) :=
  moment w t β μ (fun q => (q - meanCharge w t β μ)^2)

def FiniteThermodynamics : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (w : Edge X → ℝ)
    (D t β : ℝ), Budget w D → 1 ≤ β →
    StrictMono (meanCharge w t β) ∧ ∀ μ,
    (∀ q ∈ charges X, 0 < canonZ w t μ β q ∧
      canonZ w t μ β q = canonZ w t 0 β q * Real.exp (β*vol X*μ*q)) ∧
    (∑ q ∈ charges X, canonZ w t μ β q) = partition w t μ β ∧
    (∀ R : ∀ k, Op (Basis X k), (∀ k, Frame w t (R k)) →
      ∀ f : ℝ → ℝ, Tendsto (fun k => average (ham k w t μ) (R k) β (fun i => f (density i)))
        atTop (𝓝 (moment w t β μ f))) ∧
    (∀ d C S, Gibbs w t β μ d C S → d = meanCharge w t β μ) ∧
    HasDerivAt (free w t β) (meanCharge w t β μ) μ ∧
    HasDerivAt (meanCharge w t β) (β*vol X*fluctuation w t β μ) μ ∧
    fluctuation w t β μ ∈ Set.Ioc (0:ℝ) 1

end Heat

namespace Fixed

def Canonical {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ)
    (t d : ℝ) (ψ : Wave X) :=
  Full ψ ∧ InSector ψ d ∧ ∀ μ, ∃ E : ℝ,
    Tendsto (fun K => ev (part K ψ) (ham K w t μ)) atTop (𝓝 E) ∧
    ∀ (K : ℕ) (u : Vec (Basis X K)), mass u = 1 → Sector u d → E ≤ ev u (ham K w t μ)

def conditioned {X : Type} [Fintype X] [DecidableEq X] {K : ℕ} (w : Edge X → ℝ)
    (t μ β d : ℝ) (U : Op (Basis X K)) (f : Basis X K → ℝ) :=
  (∑ i, (if density i = d then Heat.weight (ham K w t μ) U β i else 0) * f i) /
    Heat.blockZ w t μ β U d

def canonicalMatrix {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    (w : Edge X → ℝ) (t μ β d : ℝ) (U : Op (Basis X K)) (b : Bool) : Op (Site X) :=
  of fun x y => conditioned w t μ β d U (fun i => correlation b (U i) x y)

def CanonicalGibbs {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ)
    (t β d C S : ℝ) :=
  ∀ μ, 0 < Heat.canonZ w t μ β d ∧
    ∀ R : ∀ k, Op (Basis X k), (∀ k, Heat.Frame w t (R k)) →
      Tendsto (fun k => Heat.blockZ w t μ β (R k) d) atTop (𝓝 (Heat.canonZ w t μ β d)) ∧
      Tendsto (fun k => conditioned w t μ β d (R k) (fun i => CDW (R k i))) atTop (𝓝 C) ∧
      Tendsto (fun k => conditioned w t μ β d (R k) (fun i => pairOrder (extendWave (R k i))))
        atTop (𝓝 S) ∧
      Tendsto (fun k => conditioned w t μ β d (R k) (fun i => SC (R k i))) atTop (𝓝 S)

end Fixed

namespace Spectrum
open Heat Real

def residual {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ)
    (t μ : ℝ) (ψ : Wave X) (E : ℝ) (K : ℕ) :=
  mass (ham K w t μ *ᵥ part K ψ - E • part K ψ)

def boltz (a ρ : ℕ → ℝ) (V μ β : ℝ) (i : ℕ) :=
  Real.exp (-β * (a i - μ*(V*ρ i)))

def SpectralLaw {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (t : ℝ)
    (u : ℕ → Wave X) (a ρ : ℕ → ℝ) :=
  ∀ μ β : ℝ, 0 < β →
    let b := boltz a ρ (vol X) μ β
    let Z := partition w t μ β
    HasSum b Z ∧
    (∀ d, HasSum (fun i => if ρ i = d then b i else 0) (canonZ w t μ β d)) ∧
    (∀ d C S, Gibbs w t β μ d C S →
      HasSum (fun i => b i * ρ i) (Z*d) ∧
      HasSum (fun i => b i * chargeOrder (u i)) (Z*C) ∧
      HasSum (fun i => b i * pairOrder (u i)) (Z*S)) ∧
    (∀ d C S, Fixed.CanonicalGibbs w t β d C S →
      HasSum (fun i => if ρ i = d then b i * chargeOrder (u i) else 0) (canonZ w t μ β d*C) ∧
      HasSum (fun i => if ρ i = d then b i * pairOrder (u i) else 0) (canonZ w t μ β d*S))

def TraceMatrix {X : Type} [Fintype X] [DecidableEq X]
    (w : Edge X → ℝ) (t : ℝ) (u : ℕ → Wave X) (a ρ : ℕ → ℝ) :=
  ∀ b : Bool, ∃ F : ℕ → Op (Site X),
    (∀ i, OrderMatrix (if b then pairOrder (u i) else chargeOrder (u i)) (F i) ∧
      ∀ x y, Tendsto (fun k => correlation b (part k (u i)) x y) atTop (𝓝 (F i x y))) ∧
    ∀ μ β : ℝ, 1 ≤ β →
      let p := boltz a ρ (vol X) μ β
      (∀ d C S, Gibbs w t β μ d C S →
        ∃ M : Op (Site X), OrderMatrix (if b then S else C) M ∧
          (∀ x y, HasSum (fun i => p i * F i x y) (partition w t μ β * M x y)) ∧
          ∀ R : ∀ k, Op (Basis X k), (∀ k, Frame w t (R k)) → ∀ x y,
            Tendsto (fun k => hotCorrelation w t β μ (R k) b x y) atTop (𝓝 (M x y))) ∧
      (∀ d ∈ charges X, ∀ C S, Fixed.CanonicalGibbs w t β d C S →
        ∃ M : Op (Site X), OrderMatrix (if b then S else C) M ∧
          (∀ x y, HasSum (fun i => if ρ i = d then p i * F i x y else 0)
            (canonZ w t μ β d * M x y)) ∧
          ∀ R : ∀ k, Op (Basis X k), (∀ k, Frame w t (R k)) → ∀ x y,
            Tendsto (fun k => Fixed.canonicalMatrix w t μ β d (R k) b x y) atTop (𝓝 (M x y)))

def CompleteGibbs : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (w : Edge X → ℝ) (t D : ℝ),
    Budget w D → ∃ (u : ℕ → Wave X) (a ρ : ℕ → ℝ),
      Monotone a ∧ Tendsto a atTop atTop ∧
      (∀ i, Full (u i) ∧ Domain (u i) ∧ InSector (u i) (ρ i) ∧
        ∀ μ, Tendsto (residual w t μ (u i) (a i-μ*(vol X*ρ i))) atTop (𝓝 0)) ∧
      (∀ i j, HasSum (fun s => u i s * u j s) (if i = j then (1:ℝ) else 0)) ∧
      (∀ K (v : Vec (Basis X K)), HasSum (fun i => (part K (u i) ⬝ᵥ v)^2) (mass v)) ∧
      (∀ d ∈ charges X, ∃ i, ρ i = d ∧ Fixed.Canonical w t d (u i)) ∧
      (∀ μ d, (∃ ψ, Ground w t μ ψ d) ↔ ∃ i, ρ i = d ∧ a i-μ*(vol X*ρ i) = groundE w t μ) ∧
      (∀ d ∈ charges X, ∀ β : ℝ, 1 ≤ β → ∃ C S, Fixed.CanonicalGibbs w t β d C S ∧
        ∀ C' S', Fixed.CanonicalGibbs w t β d C' S' → C = C' ∧ S = S') ∧
      SpectralLaw w t u a ρ ∧ TraceMatrix w t u a ρ

end Spectrum

namespace Euclidean
open Real Heat MeasureTheory
open scoped Matrix.Norms.Operator

/-  Each edge has a single strength t. Lengths start at three.
   Pressure uses L=n+3. Order and response use every L=n+600. -/
abbrev Box (d L : ℕ) := Fin d → Fin L
abbrev Index (d m L : ℕ) := Box d L × Fin m
abbrev Slot (d m : ℕ) := Fin m ⊕ (Fin d × Bool)
def delta {d L : ℕ} [NeZero L] (i : Fin d) (b : Bool) : Box d L :=
  Pi.single i (if b then 1 else -1)
def offset {d m L : ℕ} [NeZero m] [NeZero L] : Slot d m → Index d m L
  | .inl j => (0,j)
  | .inr (i,b) => (delta i b,0)
def neigh {d m L : ℕ} [NeZero m] [NeZero L] (x : Index d m L) :=
  univ.image fun a : Slot d m => x + offset a
def wire (d m L : ℕ) [NeZero m] [NeZero L] (e : Edge (Index d m L)) : ℝ :=
  if e.2 ∈ neigh e.1 then 1 else 0
def Link {d m L : ℕ} [NeZero m] [NeZero L] (x y : Site (Index d m L)) :=
  x.1 ≠ y.1 ∧ 0 < wire d m L (x.2,y.2)
def Crystal (d m L : ℕ) [NeZero m] [NeZero L] : Prop :=
  let w := wire d m L
  Fintype.card (Site (Index d m L)) = 2*m*L^d ∧
  (∀ e, w e = 0 ∨ w e = 1) ∧ (∀ i j, w (i,j) = w (j,i)) ∧
  (∀ i, #{j | 0 < w (i,j)} = m + 2*d) ∧ Budget w (m + 2*(d:ℝ)) ∧
  (∀ x y : Site (Index d m L), Relation.ReflTransGen Link x y) ∧
  ∀ x y : Site (Index d m L), ∃ f : Equiv.Perm (Site (Index d m L)),
    f x = y ∧ ∀ u v, Link (f u) (f v) ↔ Link u v
def scale (m : ℕ) (t : ℝ) := m * (J*t^2)
def beta (c : ℝ) (m : ℕ) (t : ℝ) := c / scale m t
def field (m : ℕ) (t h : ℝ) := scale m t * h
def press (d m : ℕ) [NeZero m] (t β μ : ℝ) (n : ℕ) :=
  Heat.free (wire d m (n+3)) t β μ
def rho (d m : ℕ) [NeZero m] (t β μ : ℝ) (n : ℕ) :=
  meanCharge (wire d m (n+3)) t β μ
/-- The side phaseIndex n + 3 runs through every length n + 600. -/
def phaseIndex (n : ℕ) := 597 + n

variable {d m L K : ℕ} [NeZero m] [NeZero L]
def wrap (a : Fin L) := min a.val (L-a.val)
def sep (i j : Box d L) := univ.sup (fun k => wrap (i k - j k))

/- Resolve each finite heat kernel in an orthonormal eigenbasis.
   The conclusions below include existence and basis independence. -/
variable {I : Type} [Fintype I] [DecidableEq I]
def frame (A : Op I) : Op I := by
  classical
  exact if h : ∃ U, Resolves A U then h.choose else 0
def kernel (A : Op I) (β : ℝ) : Op I :=
  of fun i j => ∑ k, Heat.weight A (frame A) ((2*β)/2) k * frame A k i * frame A k j
def traceSum (A : Op I) (β : ℝ) := Heat.Z A (frame A) β

/- Equal-time averages, with the full overlap in pairOp. -/
def blockCell (x : Basis (Index d m L) K) (i : Box d L) : Basis (Fin m) K :=
  fun j => x (j.1,i,j.2)
def staggerCell (x : Basis (Index d m L) K) (i : Box d L) : ℝ :=
  stagger (blockCell x i)
def chargeProduct (m K : ℕ) (i j : Box d L) (x : Basis (Index d m L) K) :=
  staggerCell x i * staggerCell x j
def sampleAt (d m L : ℕ) [NeZero m] [NeZero L] (t β μ : ℝ)
    (K : ℕ) (f : Basis (Index d m L) K → ℝ) :=
  let A := HH.ham K (wire d m L) t μ
  (∑ x, f x * kernel A β x x) / traceSum A β
def charged (m : ℕ) [NeZero m] (t β μ : ℝ) (i j : Box d L) (K : ℕ) :=
  sampleAt d m L t β μ K (chargeProduct m K i j)
def staggered (m : ℕ) [NeZero m] (t β μ : ℝ) (i j : Box d L) :=
  limUnder atTop (charged m t β μ i j)
def leg (i : Box d L) (x : Site (Fin m)) : Site (Index d m L) := (x.1,i,x.2)
def dropPair (m K : ℕ) (i : Box d L) :=
  (2*size (Fin m))⁻¹ • ∑ a : Site (Fin m),
    loc (I:=Index d m L) (a.1,i,a.2) (pairOp K)
def transferPair (m K : ℕ) (i j : Box d L) := (dropPair m K i)ᵀ * dropPair m K j
def paired (m : ℕ) [NeZero m] (t β μ : ℝ) (i j : Box d L) (K : ℕ) :=
  let A := HH.ham K (wire d m L) t μ
  (∑ x, ∑ y, kernel A β x y * transferPair m K i j x y) / traceSum A β
def pairing (m : ℕ) [NeZero m] (t β μ : ℝ) (i j : Box d L) :=
  limUnder atTop (paired m t β μ i j)
def ResolvesPair (d m L : ℕ) [NeZero m] [NeZero L] (t β μ : ℝ)
    (M : Op (Site (Index d m L))) :=
  ∀ R : ∀ q, Op (Basis (Index d m L) q), (∀ q, Frame (wire d m L) t (R q)) →
    ∀ x y, Tendsto (fun q => hotCorrelation (wire d m L) t β μ (R q) true x y)
      atTop (𝓝 (M x y))

/- The oscillator coordinate in the displaced basis. -/
variable {X : Type} [Fintype X] [DecidableEq X]
def ladder (k : ℕ) : Op (Ion k) :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.2.val+1 = j.2.val then √(j.2.val:ℝ) else 0
def side (b : Bool) (k : ℕ) := if b then (ladder k)ᵀ else ladder k
def bareB (K : ℕ) := ladder K - diagonal charge
def mode (X : Type) [Fintype X] [DecidableEq X] (b : Bool) (K : ℕ) :=
  (vol X)⁻¹ • ∑ x : Site X, sign x.1 • loc x (side b K)
def coordinate (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :=
  mode X false K + mode X true K - (2:ℝ) • diagonal (stagger (X:=X) (K:=K))
def intensityAt {I : Type} [Fintype I] [DecidableEq I] (A : Op I) (β : ℝ) (F : Op I) :=
  (∑ i, (kernel A β i) ⬝ᵥ ((Fᵀ * F) i)) / traceSum A β
def motion (w : Edge X → ℝ) (t β μ : ℝ) (K : ℕ) :=
  intensityAt (ham K w t μ) β (coordinate X K)
def displacement (w : Edge X → ℝ) (t β μ : ℝ) :=
  limUnder atTop (motion w t β μ)

/- Real pair phases measured on bonds of the original torus.
   The directed one-electron phases have half the pair angle. -/
abbrev COp (I : Type) := Matrix I I ℂ
def complexify {I : Type} (A : Op I) : COp I := A.map Complex.ofReal
def inbound (K : ℕ) (r γ : Bool) : Op (Duo K) := if r then (directed K γ)ᵀ else directed K γ
abbrev Hops (X : Type) := Edge X → Bool → ℂ
def edgeC (K : ℕ) (e : Edge X) (z : Bool → ℂ) : COp (Basis X K) :=
  ∑ r : Bool, ∑ γ : Bool, z r • complexify (JW e (inbound K r γ))
def kineticC (K : ℕ) (w : Edge X → ℝ) (z : Hops X) : COp (Basis X K) :=
  ∑ e, w e • edgeC K e (z e)
def diagonalC (E : I → ℝ) : COp I := diagonal (fun i => (-E i : ℂ))
def shiftC (K : ℕ) (w : Edge X → ℝ) (t μ : ℝ) (z : Hops X) :=
  t • kineticC K w z + μ • complexify (diagonal total : Op (Basis X K))
def generator (K : ℕ) (w : Edge X → ℝ) (t μ β : ℝ) (z : Hops X) :=
  diagonalC (fun i : Basis X K => β * energy i) + β • shiftC K w t μ z
def peierls (A : Edge X → ℝ) (s : ℂ) : Hops X :=
  fun e r => Complex.exp (-Complex.I * (sign r:ℂ) * (s * A e) / 2)
def cutFlux (w : Edge X → ℝ) (t μ β : ℝ) (A : Edge X → ℝ) (K : ℕ) (s : ℂ) :=
  trace ((1 : COp (Basis X K)) * NormedSpace.exp (generator K w t μ β (peierls A s)))
def crystalZ (w : Edge X → ℝ) (t μ β : ℝ) (A : Edge X → ℝ) (s : ℂ) :=
  limUnder atTop fun K => cutFlux w t μ β A K s
def onReal (f : ℂ → ℂ) (x : ℝ) := (f x).re
def action (f : ℂ → ℂ) (x : ℝ) := -log (onReal f x)
def curvature (f : ℂ → ℂ) := deriv (deriv (action f)) 0
def response (w : Edge (Index d m L) → ℝ) (t μ β : ℝ) (A : Edge (Index d m L) → ℝ) :=
  deriv (deriv (fun s => action (crystalZ w t μ β A) s / β)) 0

abbrev Roads (d L : ℕ) := Box d L × Fin d
def diff (q : Box d L → ℝ) (e : Roads d L) := q e.1 - q (e.1 + delta e.2 true)
def oneWay (F : Roads d L → ℝ) (x y : Box d L) := ∑ j, if y = x + delta j true then F (x,j) else 0
def attach (F : Roads d L → ℝ) (m : ℕ) (e : Edge (Index d m L)) :=
  oneWay F e.1.1 e.2.1 - oneWay F e.2.1 e.1.1
def pulse (m : ℕ) [NeZero m] (c t k : ℝ) (F : Roads d L → ℝ) :=
  response (wire d m L) t (field m t k) (beta c m t) (attach F m)
def intensity (F : Roads d L → ℝ) := ∑ j, F j ^ 2
def transverse (F : Roads d L → ℝ) :=
  ∀ p : Box d L → ℝ, ∑ j, diff p j * F j = 0
def ratio (m : ℕ) [NeZero m] (c t k : ℝ) (F : Roads d L → ℝ) :=
  pulse m c t k F / intensity F
def straight (L : ℕ) (a : Fin d) (j : Roads d L) := if j.2 = a then (1:ℝ) else 0
def cycle (d m L : ℕ) [NeZero L] [NeZero m] (c t k : ℝ) (a : Fin d) :=
  ((L:ℝ)^2/(L:ℝ)^d) * pulse m c t k ((L:ℝ)⁻¹ • straight L a)
def Flat (F : Roads d L → ℝ) (u : ℝ) : Prop :=
  0 ≤ u ∧ (∀ e, |F e| ≤ 1) ∧
    ∀ x y a, |F (y,a) - F (x,a)| ≤ u * sep x y
def toll (L : ℕ) := 4 * exp (-(L:ℝ)/32)
def Weak (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ (F : Roads d (phaseIndex n+3) → ℝ) (r : ℝ),
    Flat F r → |pulse m c t k F| ≤ A * (r+toll (phaseIndex n+3)) *
      (↑(phaseIndex n+3:ℕ):ℝ)^d
def Quiet (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ (F : ∀ n, Roads d (phaseIndex n+3) → ℝ) (r : ℕ → ℝ) (p : ℝ), 0 < p →
    Tendsto r atTop (𝓝 0) →
    (∀ᶠ n in atTop, Flat (F n) (r n) ∧
      p * (↑(phaseIndex n+3:ℕ):ℝ)^d ≤ intensity (F n)) →
    Tendsto (fun n => ratio m c t k (F n)) atTop (𝓝 0)
def Still (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  Weak d m c t k ∧ Quiet d m c t k ∧ ∀ i : Fin d,
    Tendsto (fun n => cycle d m (phaseIndex n+3) c t k i) atTop (𝓝 0)
def Stiff (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ F : Roads d (phaseIndex n+3) → ℝ, transverse F →
    scale m t/6 * intensity F ≤ pulse m c t k F
def Flowing (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  0 < scale m t/6 ∧ Stiff d m c t k ∧
    ∀ᶠ n in atTop, ∀ i : Fin d, scale m t/6 ≤ cycle d m (phaseIndex n+3) c t k i

/- Real transverse probes at nonzero lattice momentum. -/
def polar (P : Fin d → ℝ) (f : Box d L → ℝ) (i : Roads d L) :=
  P i.2 * f i.1
def Profile (f : Box d L → ℝ) (u : ℝ) :=
  0 ≤ u ∧ (∀ x, |f x| ≤ 1) ∧ ∀ x y, |f y-f x| ≤ u * sep x y

def PolarBound (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ (P : Fin d → ℝ) (f : Box d (phaseIndex n+3) → ℝ) (r : ℝ),
    (∀ a, |P a| ≤ 1) → Profile f r →
      |pulse m c t k (polar P f)| ≤ A * (4*r^2+toll (phaseIndex n+3)) *
        (↑(phaseIndex n+3:ℕ):ℝ)^d

def frequency (L k : ℕ) := (k:ℝ) * (2 * π) / L
def cosine (L k : ℕ) (b : Fin d) (x : Box d L) := cos (frequency L k * (x b).val)
def polarization (a i : Fin d) := if i = a then (1:ℝ) else 0
def transverseWave (L k : ℕ) (a b : Fin d) := polar (polarization a) (cosine L k b)

def WaveTest (d L : ℕ) [NeZero L] :=
  ∀ (a b : Fin d), a ≠ b → ∀ j : ℕ, 0 < j → 2*j < L →
    let F := transverseWave L j a b
    transverse F ∧ (∑ i, F i) = 0 ∧ intensity F = (L:ℝ)^d/2 ∧
      Flat F (frequency L j)

def LowWaves (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  (∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, let L := phaseIndex n+3
    ∀ (a b : Fin d), a ≠ b → ∀ j : ℕ, 0 < j → 2*j < L →
      |ratio m c t k (transverseWave L j a b)| ≤ A * (4*(frequency L j)^2 + toll L)) ∧
    ∀ (a b : Fin d), a ≠ b → ∀ j : ℕ → ℕ, (∀ᶠ n in atTop, 0 < j n ∧ 2*j n < phaseIndex n+3) →
      Tendsto (fun n => frequency (phaseIndex n+3) (j n)) atTop (𝓝 0) →
      Tendsto (fun n => ratio m c t k (transverseWave (phaseIndex n+3) (j n) a b)) atTop (𝓝 0)

def HighWaves (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, let L := phaseIndex n+3
    ∀ (a b : Fin d), a ≠ b → ∀ j : ℕ, 0 < j → 2*j < L →
      scale m t/6 ≤ ratio m c t k (transverseWave L j a b)

/- Equal-time structure factor and static susceptibility of the bare,
   uniform pair. The time variable runs through the fraction s of β. -/
def annihilate (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) : Op (Basis X K) :=
  (size (Site X))⁻¹ • ∑ x, loc x (pairOp K)
def band (H A : Op I) (β s : ℝ) :=
  trace (kernel H ((1-s)*β) * (Aᵀ * (kernel H (s*β) * A))) / traceSum H β
def strip (w : Edge X → ℝ) (t β μ : ℝ) (K : ℕ) :=
  band (ham K w t μ) (annihilate X K) β
def physical (w : Edge X → ℝ) (t β μ s : ℝ) :=
  limUnder atTop (fun K => strip w t β μ K s)
def cut (w : Edge X → ℝ) (t β μ : ℝ) (K : ℕ) :=
  β * vol X * ∫ s in Set.Ioo (0:ℝ) 1, strip w t β μ K s
def susceptibility (w : Edge X → ℝ) (t β μ : ℝ) :=
  β * vol X * ∫ s in Set.Ioo (0:ℝ) 1, physical w t β μ s
def pairWeight (d m L : ℕ) [NeZero m] [NeZero L] (t β μ : ℝ) :=
  vol (Index d m L) * (avg fun x : Box d L => avg fun y : Box d L => pairing m t β μ x y)

def TraceControl (d m : ℕ) [NeZero m] (t β μ : ℝ) :=
  ∀ L : ℕ, ∀ [NeZero L], 3 ≤ L → let w := wire d m L
    let S := pairWeight d m L t β μ
    let D := m + 2*(d:ℝ)
    let A := 2 + β*(12 + (128*D*|t| + 4*|μ|) + 4*(4*(8*D*|t|+|μ|)+16/β))
    (∀ K : ℕ, trace (kernel (ham K w t μ) β * annihilate (Index d m L) K) = 0) ∧
    (∀ s ∈ Set.Ioo (0:ℝ) 1, Tendsto (fun K => strip w t β μ K s)
      atTop (𝓝 (physical w t β μ s)) ∧ |vol (Index d m L) * physical w t β μ s - S| ≤ A) ∧
    IntegrableOn (physical w t β μ) (Set.Ioo 0 1) ∧
    Tendsto (cut w t β μ) atTop (𝓝 (susceptibility w t β μ)) ∧
    0 ≤ S ∧ 0 ≤ susceptibility w t β μ ∧ susceptibility w t β μ ≤ β * (S+2) ∧
    |susceptibility w t β μ - β * S| ≤ β * A
def exponent2 (m : ℕ) (β t : ℝ) := 1 / (2 + 2048*β*t*m)
def envelope2 (u : ℝ) (r : ℕ) := exp u * ((r:ℝ)+1) ^ (-u)
def depth (r : ℕ) := ((r:ℝ)+1)^(-(1/1024:ℝ))
def nearby := ∑ r ∈ range (9999+1), (↑(8*(r+1):ℕ):ℝ) * 2
def baseline := (exp (-2)/6)^2 / 8
def column (L : ℕ) := (L:ℝ)^2 * (baseline * depth L) - nearby
def RisingPair (d m : ℕ) [NeZero m] (t β μ : ℝ) :=
  let S := fun n => pairWeight d m (phaseIndex n+3) t β μ
  let χ := fun n => susceptibility (wire d m (phaseIndex n+3)) t β μ
  Tendsto S atTop atTop ∧ Tendsto χ atTop atTop ∧
    Tendsto (fun n => χ n / (β * S n)) atTop (𝓝 1)
def BulkStatic (m : ℕ) [NeZero m] (t β μ : ℝ) :=
  ∀ᶠ n in atTop, let L := phaseIndex n+3
    β * vol (Index 3 m L) * baseline ≤ susceptibility (wire 3 m L) t β μ
def PowerLaw (m : ℕ) [NeZero m] (t β μ : ℝ) :=
  0 < exponent2 m β t ∧ 0 < baseline ∧
    ∀ᶠ n in atTop, ∀ x y : Box 2 (phaseIndex n+3), 10000 ≤ sep x y →
      baseline * depth (sep x y) ≤ pairing m t β μ x y ∧
        |pairing m t β μ x y| ≤ envelope2 (exponent2 m β t) (sep y x)
def Census (m : ℕ) [NeZero m] (t β μ : ℝ) :=
  Tendsto (fun n => pairWeight 2 m (phaseIndex n+3) t β μ) atTop atTop ∧
    ∀ᶠ n in atTop, let L := phaseIndex n+3
      ∃ ρ C S, ∃ M : Op (Site (Index 2 m L)),
        Gibbs (wire 2 m L) t β μ ρ C S ∧ ResolvesPair 2 m L t β μ M ∧ OrderMatrix S M ∧
        pairWeight 2 m L t β μ = vol (Index 2 m L) * S ∧ 2*m*column L ≤ vol (Index 2 m L) * S
def PlanarBound (m L : ℕ) [NeZero m] [NeZero L] (t β μ : ℝ) (u : ℝ) :=
  ∃ M : Op (Site (Index 2 m L)), ResolvesPair 2 m L t β μ M ∧
    (∀ i j, |M i j| ≤ envelope2 u (sep j.2.1 i.2.1)) ∧
    (∀ v, 0 ≤ ev v M ∧ ev v M ≤ 32 * envelope2 u L * vol (Index 2 m L) * mass v) ∧
    (∀ i j : Box 2 L, |pairing m t β μ i j| ≤ envelope2 u (sep j i))
def UniformPlane (m : ℕ) [NeZero m] (t β : ℝ) :=
  let u := exponent2 m β t
  0 < u ∧ Tendsto (fun r : ℕ => 32 * envelope2 u r) atTop (𝓝 0) ∧
  (∀ L : ℕ, ∀ [NeZero L], 3 ≤ L → ∀ μ, PlanarBound m L t β μ u ∧
    pairWeight 2 m L t β μ ≤ 32 * envelope2 u L * vol (Index 2 m L)) ∧
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop, let L := phaseIndex n+3
    ∀ μ, susceptibility (wire 2 m L) t β μ / (β * vol (Index 2 m L)) < ε

/- The limiting single-cell problem after aligning the transverse
components. Its two branch slopes fix the references for the jump. -/
abbrev Spin := ℝ × ℝ
def spinLen (A : Spin) := √(A.1 ^ 2 + A.2 ^ 2)
def Valid (A : Spin) := 0 ≤ A.2 ∧ A.1 ^ 2 + A.2 ^ 2 ≤ 1
def entropy (r : ℝ) := Real.binEntropy ((1+r)/2)
def freeCell (D c h : ℝ) (A B : Spin) :=
  D * A.1 * B.1 - A.2 * B.2 - h * (A.1 + B.1) - (entropy (spinLen A) + entropy (spinLen B)) / c
def Minimizes (D c h : ℝ) (A B : Spin) :=
  Valid A ∧ Valid B ∧ ∀ X Y, Valid X → Valid Y → freeCell D c h A B ≤ freeCell D c h X Y
def pole (u : ℝ) : Spin := (u,0)
def latitude (D h R : ℝ) : Spin := (h/(D+1),√(R^2-(h/(D+1))^2))
def Axial (p : ℝ × ℝ) (A B : Spin) :=
  (A = pole p.1 ∧ B = pole p.2) ∨ (A = pole p.2 ∧ B = pole p.1)

def costC (D c : ℝ) (p : ℝ → ℝ × ℝ) (h : ℝ) :=
  freeCell D c h (pole (p h).1) (pole (p h).2)
def costS (D c R h : ℝ) := freeCell D c h (latitude D h R) (latitude D h R)

def axialBond (D c z w : ℝ) := 2*c*D*(1-z^2+w^2)
def mixedBond (D c z u : ℝ) := 2*c*D*(1-z*u)
def pairBond (D c u r : ℝ) := 2*c*D*(1-u^2)+2*c*r^2
def costs (D c z w u r : ℝ) :=
  let K := 2*c*r^2
  let P := (axialBond D c z w + pairBond D c u r)/2 - mixedBond D c z u
  K > c/5 ∧ P = c*(D*(w^2-(u-z)^2)+r^2) ∧ 2*K ≤ P ∧
  K ≤ axialBond D c z w - (2*c*D*(1-z^2-w^2))
def Selected (c H z v : ℝ) :=
  ∃ R : ℝ, ∃ p : ℝ → ℝ × ℝ,
    R ∈ Set.Ioo (1023/1024:ℝ) 1 ∧ R = tanh (c*R) ∧
    z = ((p H).1+(p H).2)/2 ∧ v = H/(Δ+1) ∧
    (∀ h ∈ Set.Icc 0 (Δ-1/32),
      (p h).1 ∈ Set.Icc (1023/1024:ℝ) 1 ∧ (p h).2 ∈ Set.Icc (-1:ℝ) (-1023/1024) ∧
      (p h).1 = tanh (c*(h-Δ*(p h).2)) ∧ (p h).2 = tanh (c*(h-Δ*(p h).1)) ∧
      1/3 < (latitude Δ h R).2 ∧
      ∀ A B, Minimizes Δ c h A B ↔
        (h ≤ H ∧ Axial (p h) A B) ∨
        (H ≤ h ∧ A = latitude Δ h R ∧ B = latitude Δ h R)) ∧
    costC Δ c p H = costS Δ c R H ∧ HasDerivAt (costC Δ c p) (-2*z) H ∧
    HasDerivAt (costS Δ c R) (-2*v) H ∧
    costs Δ c z (((p H).1-(p H).2)/2) v (latitude Δ H R).2

def limitingJump := √(Δ^2-1)/(Δ+1)
def jumpError (c : ℝ) := 4 * exp (-(c/20)) + exp (-(c/32)) + 4/c/(Δ+1)

/- The two sides and the density jump.
   The densities a,b count electrons per site. Pressure couples to n−1. -/
def Corner (P : ℝ → ℝ) (q : ℝ → ℕ → ℝ) (u a b : ℝ) : Prop :=
  HasDerivWithinAt P (a-1) (Set.Iio u) u ∧
  HasDerivWithinAt P (b-1) (Set.Ioi u) u ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[<] u, ∀ᶠ n in atTop, |1+q y n-a| < ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[>] u, ∀ᶠ n in atTop, |1+q y n-b| < ε) ∧
  (∀ x < u, ∀ᶠ n in atTop, 1+q x n < 1001/1000) ∧
  (∀ x > u, ∀ᶠ n in atTop, 1799/1000 < 1+q x n) ∧
  ∀ p ∈ Set.Ioo a b, ∀ x ≠ u, P u - (p-1)*u < P x - (p-1)*x
def Gap (c z v a b : ℝ) :=
  1 ≤ a ∧ a < 1001/1000 ∧ 1799/1000 < b ∧ b < 1901/1000 ∧
  |(a-1)-z| ≤ 2*exp (-(c/20)) ∧ |(b-1)-v| ≤ 2*exp (-(c/20)) ∧
  (1-5*exp (-(c/20)))*(v-z) ≤ b-a ∧ 799/1000 ≤ b-a
/-- All inverse densities on a compact subinterval of the gap approach
the same field. A large derivative occurs inside that density interval. -/
def Rounding (d m : ℕ) [NeZero m] (t β u a b : ℝ) :=
  ∀ p q : ℝ, a < p → p < q → q < b → ∀ ε : ℝ, 0 < ε → ∀ R : ℝ,
    ∀ᶠ n in atTop,
      (∀ r ∈ Set.Icc p q, ∃! x, 1 + rho d m t β x n = r) ∧
      (∀ x, 1 + rho d m t β x n ∈ Set.Icc p q → |x-u| < ε) ∧
      ∃ x, 1 + rho d m t β x n ∈ Set.Ioo p q ∧
        R < β * vol (Index d m (n+3)) * fluctuation (wire d m (n+3)) t β x

def Located (q : ℝ → ℕ → ℝ) (u a b : ℝ) :=
  ∀ p ∈ Set.Ioo a b, ∀ x : ℝ,
    ((∀ y < x, ∀ᶠ n in atTop, 1+q y n < p) ∧
      (∀ y > x, ∀ᶠ n in atTop, p < 1+q y n)) ↔ x = u
def CornerAt (d m : ℕ) [NeZero m] (c t h z v : ℝ) :=
  let β := beta c m t
  ∃ P : ℝ → ℝ, (∀ μ, Tendsto (press d m t β μ) atTop (𝓝 (P μ))) ∧
    ConvexOn ℝ Set.univ P ∧ (∀ μ, P μ = P (-μ)) ∧
    (∀ n, rho d m t β 0 n = 0) ∧
    ∃ a b, Gap c z v a b ∧ Corner P (rho d m t β) (field m t h) a b ∧
      Rounding d m t β (field m t h) a b ∧ Located (rho d m t β) (field m t h) a b ∧
      ¬DifferentiableAt ℝ P (field m t h) ∧ |(b-a)-limitingJump| ≤ jumpError c
def Doped (d m : ℕ) [NeZero m] (c t h : ℝ) :=
  ∃ δ > 0, ∀ k ∈ Set.Ioc h (Δ-1/32),
    (∀ n, 1 + rho d m t (beta c m t) (field m t k) n ≤ 2 - δ) ∧
    ∀ᶠ n in atTop, 1799/1000 < 1 + rho d m t (beta c m t) (field m t k) n
def ChargeAt (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ x y : Box d (phaseIndex n+3),
    Tendsto (charged m t (beta c m t) (field m t k) x y) atTop
      (𝓝 (staggered m t (beta c m t) (field m t k) x y)) ∧
    6/25 ≤ staggered m t (beta c m t) (field m t k) x y
def LatticeAt (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop,
    Tendsto (motion (wire d m (phaseIndex n+3)) t (beta c m t) (field m t k)) atTop
      (𝓝 (displacement (wire d m (phaseIndex n+3)) t (beta c m t) (field m t k))) ∧
    2/5 ≤ displacement (wire d m (phaseIndex n+3)) t (beta c m t) (field m t k)
def ShortPair (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ i j : Box d (phaseIndex n+3),
    Tendsto (paired m t (beta c m t) (field m t k) i j) atTop
      (𝓝 (pairing m t (beta c m t) (field m t k) i j)) ∧
    |pairing m t (beta c m t) (field m t k) i j| ≤ exp (-(sep i j:ℝ)/4)
def LeftOrder (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ChargeAt d m c t k ∧ LatticeAt d m c t k ∧ ShortPair d m c t k
def ShortCharge (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ i j : Box d (phaseIndex n+3),
    Tendsto (charged m t (beta c m t) (field m t k) i j) atTop
      (𝓝 (staggered m t (beta c m t) (field m t k) i j)) ∧
    (i ≠ j → |staggered m t (beta c m t) (field m t k) i j| ≤
      3 * exp (-(sep i j:ℝ)/4))
def pairFloor := (exp (-2)/6)^2 * (1/2)
def LongPair (m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ x y : Box 3 (phaseIndex n+3), x ≠ y →
    pairFloor ≤ pairing m t (beta c m t) (field m t k) x y
def Extensive (m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, let L := phaseIndex n+3
    ∃ ρ C S, ∃ M : Op (Site (Index 3 m L)),
      Gibbs (wire 3 m L) t (beta c m t) (field m t k) ρ C S ∧
      ResolvesPair 3 m L t (beta c m t) (field m t k) M ∧ OrderMatrix S M ∧
      pairFloor/2 ≤ S

/- x,y are arbitrary microscopic labels. Their cell arguments
   vary independently on each torus, subject to periodic distance. -/
def gain (m : ℕ) (t : ℝ) := (2*size (Fin m))^2 / t^2
def cap : ℝ := 3^14
def pref (m : ℕ) (t : ℝ) := gain m t * (16 * (cap * 3))
def tight {m : ℕ} (a : Bool) (t : ℝ) (i j : Box d L) (M : Op (Site (Index d m L))) :=
  ∀ x y s r : Site (Fin m),
    |M (leg i x) (leg j y) - (if a then M (leg i s) (leg j r) else 0)| ≤
      pref m t * exp (-(sep i j:ℝ)/4)
def Tracked (d m : ℕ) [NeZero m] (a : Bool) (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ M, ResolvesPair d m (phaseIndex n+3) t (beta c m t) (field m t k) M →
    ∀ i j, i ≠ j → tight a t i j M
def Floor (d m : ℕ) [NeZero m] (c t k : ℝ) (f : ℕ → ℝ) :=
  ∀ᶠ r : ℕ in atTop, ∀ᶠ n in atTop, ∀ M,
    ResolvesPair d m (phaseIndex n+3) t (beta c m t) (field m t k) M →
      ∀ i j, r ≤ sep i j → ∀ x y, f (sep i j) ≤ M (leg i x) (leg j y)

def pairCap (d m : ℕ) := 2*(m:ℝ)*(1+8*d:ℝ)^d

def BoundedPair (d m : ℕ) [NeZero m] (t β μ : ℝ) :=
  ∀ᶠ n in atTop, let L := phaseIndex n+3
    pairWeight d m L t β μ ≤ pairCap d m ∧
    susceptibility (wire d m L) t β μ ≤ β * (pairCap d m + 2) ∧
    ∃ M, ResolvesPair d m L t β μ M ∧
      ∀ v, 0 ≤ ev v M ∧ ev v M ≤ (1 + pref m t) * pairCap d m * mass v
def Checkerboard (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  LeftOrder d m c t k ∧ Still d m c t k ∧ Tracked d m false c t k ∧
    PolarBound d m c t k ∧ LowWaves d m c t k ∧ BoundedPair d m t (beta c m t) (field m t k)

def Coherent (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ShortCharge d m c t k ∧ Flowing d m c t k ∧ Tracked d m true c t k ∧
  HighWaves d m c t k ∧
  (d = 3 → LongPair m c t k ∧ Extensive m c t k ∧
    Floor 3 m c t k (fun _ => pairFloor/2) ∧
    RisingPair 3 m t (beta c m t) (field m t k) ∧ BulkStatic m t (beta c m t) (field m t k)) ∧
  (d = 2 → PowerLaw m t (beta c m t) (field m t k) ∧ Census m t (beta c m t) (field m t k) ∧
    RisingPair 2 m t (beta c m t) (field m t k) ∧ Floor 2 m c t k (fun r => baseline/2 * depth r))

def Separating (P Q : ℝ → Prop) (h : ℝ) :=
  (∀ k, ¬(P k ∧ Q k)) ∧ ∀ j ∈ Set.Icc 0 (Δ-1/32),
    ((∀ k ∈ Set.Ico 0 j, P k) ∧ (∀ k ∈ Set.Ioc j (Δ-1/32), Q k)) ↔ j = h

def UniqueBoundary (d m : ℕ) [NeZero m] (c t h : ℝ) :=
  let χ := fun k n => susceptibility (wire d m (phaseIndex n+3)) t (beta c m t) (field m t k)
  Separating (Checkerboard d m c t) (Coherent d m c t) h ∧
    Separating (fun k => ∃ B, ∀ᶠ n in atTop, χ k n ≤ B) (fun k => Tendsto (χ k) atTop atTop) h
def Direct (d : ℕ) :=
  Tendsto jumpError atTop (𝓝 0) ∧
  ∀ᶠ c : ℝ in atTop, ∃ H z v, Selected c H z v ∧
    H ∈ Set.Ioo (√(Δ^2-1)) (√(Δ^2-1)+4/c) ∧
    H < Δ-1/32 ∧ v = H/(Δ+1) ∧ z ∈ Set.Icc 0 (exp (-(c/32))) ∧
    v-z ∈ Set.Icc (4/5:ℝ) (9/10) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
      0 < t ∧ 2 ≤ beta c m t ∧ ∃ h ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32), |h-H| < η ∧
        CornerAt d m c t h z v ∧ Doped d m c t h ∧
        (∀ k ∈ Set.Ico 0 h, Checkerboard d m c t k) ∧
        (∀ k ∈ Set.Ioc h (Δ-1/32), Coherent d m c t k) ∧
        (∀ μ, TraceControl d m t (beta c m t) μ) ∧
        UniqueBoundary d m c t h ∧ (d = 2 → UniformPlane m t (beta c m t))

/- Link the response to analytic partition sums and genuine derivatives.
   Finite cutoff removal is inside each fixed torus. -/
def FluxLaw (d m L : ℕ) [NeZero m] [NeZero L] (t μ β : ℝ) (A : Edge (Index d m L) → ℝ) :=
  let w := wire d m L
  let f := crystalZ w t μ β A
  let g := cutFlux w t μ β A
  let E := fun x => action f x / β
  TendstoLocallyUniformlyOn g f atTop Set.univ ∧ Differentiable ℂ f ∧
    (∀ z, f (-z) = f z) ∧ (∀ s : ℝ, (f s).im = 0) ∧
    (∀ s, 0 < onReal f s) ∧ onReal f 0 = Heat.partition w t μ β ∧
    HasDerivAt E 0 0 ∧ HasDerivAt (deriv E) (response w t μ β A) 0 ∧
    Tendsto (fun K => curvature (g K) / β) atTop (𝓝 (response w t μ β A))

def Operators : Prop :=
  (∀ (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) (e : Edge X) (u : Bool),
    dressed K ((fermion (left e) u)ᵀ * fermion (right e) u) = JW e (directed K u)) ∧
  (∀ K (x y : Ion K), HasSum (fun n : ℕ => if x.1 = y.1 then
    numberWave x n * (√(↑(n+1):ℝ) * numberWave y (n+1)) else 0) (bareB K x y)) ∧
  (∀ (X : Type) [Fintype X] [DecidableEq X] K,
    coordinate X K = (vol X)⁻¹ • ∑ x : Site X, sign x.1 • loc x (bareB K + (bareB K)ᵀ)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A : Op I), Aᵀ = A →
    Resolves A (frame A) ∧ ∀ U, Resolves A U → ∀ β,
      kernel A β = Uᵀ * diagonal (Heat.weight A U β) * U ∧ traceSum A β = Heat.Z A U β

def Tori : Prop :=
  ∀ (d m L : ℕ) [NeZero m] [NeZero L], 3 ≤ L → let w := wire d m L
    Crystal d m L ∧ WaveTest d L ∧ (∀ t μ β, 0 < β → ∀ A, FluxLaw d m L t μ β A) ∧
    ∀ t β, 1 ≤ β → meanCharge w t β 0 = 0 ∧ StrictMono (meanCharge w t β) ∧
      ∀ μ, |meanCharge w t β μ| < 1 ∧ free w t β μ = free w t β (-μ) ∧
        HasDerivAt (free w t β) (meanCharge w t β μ) μ ∧
        (∃ C S, ∃ M : Op (Site (Index d m L)), Gibbs w t β μ (meanCharge w t β μ) C S ∧
          ResolvesPair d m L t β μ M ∧ OrderMatrix S M ∧
          S = avg fun i : Box d L => avg fun j : Box d L => pairing m t β μ i j) ∧
        (∀ i j : Box d L, Tendsto (paired m t β μ i j) atTop (𝓝 (pairing m t β μ i j)) ∧
          Tendsto (charged m t β μ i j) atTop (𝓝 (staggered m t β μ i j))) ∧
        (2 ≤ β → Tendsto (motion w t β μ) atTop (𝓝 (displacement w t β μ)))

end Euclidean

/-- On the periodic decorated tori at U = g = ω = 1, fix one cell size,
positive hopping, and temperature before varying the chemical potential.
The same pressure corner separates the full intervals in Direct. -/
theorem euclidean_transition :
    Microscopic ∧ LatticeCAR ∧ Variational ∧ WaveOrder ∧ FarOrder ∧
    Heat.ThermalValidity ∧ Heat.FiniteThermodynamics ∧ Spectrum.CompleteGibbs ∧
    Euclidean.Operators ∧ Euclidean.Tori ∧ ∀ d, 2 ≤ d → d ≤ 3 → Euclidean.Direct d := by
  sorry

end HH
