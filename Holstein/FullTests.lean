module

public import Holstein.TraceTests

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {w : Edge X → ℝ} {A U : Op (Basis X K)} {D t x y s h β : ℝ}

variable {b : ℝ} {F : ∀ K, Op (Basis X K)}
    {G : ∀ K, Vec (Basis X K) → ℝ}

theorem low_part (v : Vec (Spins X)) (K : ℕ) : part K (extendWave (low 0 v)) = low K v := by
  rw [pad_part (Nat.zero_le K)]
  let h := Nat.zero_le K
  funext i
  by_cases r : i ∈ Set.range (grow (X:=X) h)
  · obtain ⟨s,rfl⟩ := r
    rw [spread_on (grow_inj h)]
    by_cases l : s ∈ Set.range (atomGround (X:=X) 0)
    · obtain ⟨u,rfl⟩ := l
      unfold low
      rw [spread_on (atoms 0),show grow h (atomGround 0 u) = atomGround K u by rfl,
        spread_on (atoms K)]
    exact (spread_off v l).trans (spread_off v (fun ⟨u,e⟩ =>
      l ⟨u,grow_inj h (show grow h (atomGround 0 u) = grow h s from e)⟩)).symm
  rw [spread_off _ r]
  exact (spread_off v (fun ⟨u,e⟩ => r ⟨atomGround 0 u,e⟩)).symm

def ideal (w : Edge X → ℝ) (h b : ℝ) (G : ∀ K, Vec (Basis X K) → ℝ) : ℝ :=
  average (spin w h) (frame (spin w h)) b
    (fun i => G 0 (low 0 (frame (spin w h) i)))

theorem ideal_limit (w : Edge X → ℝ) (h b : ℝ) (f : Compatible F G) :
    Tendsto (fun k => average (spin w h) (frame (spin w h)) b
      (fun i => ev (low k (frame (spin w h) i)) (F k))) atTop (𝓝 (ideal w h b G)) := by
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  have a := f.lim 0 _ ((low_norm _ _).trans ((complete (spin_sym w h)).1.mass_eq i))
  simpa only [low_part] using a

def measured (w : Edge X → ℝ) (t μ β : ℝ) (G : ∀ K, Vec (Basis X K) → ℝ) (a : ℝ) : Prop :=
  ∀ R : ∀ k, Op (Basis X k), (∀ k, Frame w t (R k)) →
    Tendsto (fun k => average (ham k w t μ) (R k) β (fun i => G k (R k i))) atTop (𝓝 a)

theorem unique_measured [Nonempty X] {v u : ℝ} (h₁ : measured w t x β G v)
    (h₂ : measured w t x β G u) : v = u := by
  choose R a using fun i => exists_frame i w t
  exact tendsto_nhds_unique (h₁ R a) (h₂ R a)

variable [Nonempty X]

theorem projection_dual (hw : Budget w D) (h : ℝ) (hb : 0 < b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ F : ∀ K, Op (Basis X K), ∀ G : ∀ K, Vec (Basis X K) → ℝ,
      Compatible F G → ∃ a, measured w t (t^2*h) (b/t^2) G a ∧ |a - ideal w h b G| < ε := by
  have r := (trace_convergence hw h hb (half_pos he)).curry
  filter_upwards [r,(cold hb).eventually (eventually_ge_atTop 1)] with t ht hβ F G f
  obtain ⟨a,u⟩ := observed (t:=t) hw hβ (t^2*h) f
  refine ⟨a,fun R y => (u R y).1,lt_of_le_of_lt ?_ (half_lt_self he)⟩
  choose R aR using fun i => exists_frame i w t
  apply le_of_tendsto (((u R aR).2.sub (ideal_limit w h b f)).abs)
  filter_upwards [ht] with k hk
  exact (hk (R k) ((aR k).eigen _) (F k) (f.bnd k)).le

abbrev Infinity (X : Type) := Site X → Label × ℕ
def sectionOp (B : Op (Infinity X)) (K : ℕ) : Op (Basis X K) :=
  B.submatrix number number

omit [Nonempty X] in
theorem test_compatible (B : Op (Infinity X)) (g : ∀ k, Bnd (sectionOp B k) 1) :
    Compatible (sectionOp B) (fun k v => ev v (sectionOp B k)) := by
  have e (i j) (h : i ≤ j) (v : Vec (Basis X i)) :
      ev (part j (extendWave v)) (sectionOp B j) = ev v (sectionOp B i) := by
    rw [pad_part h,spread_ev (grow_inj h) (A:=sectionOp B i) (fun _ _ => rfl)]
  refine ⟨g,fun i j h v _ => (e i j h v).ge,fun i v _ => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop i] with j h
  exact (e i j h v).symm

theorem trace_full (hw : Budget w D) (h : ℝ) (hb : 0 < b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ B : Op (Infinity X), (∀ k, Bnd (sectionOp B k) 1) →
      ∃ a, measured w t (t^2*h) (b/t^2) (fun k v => ev v (sectionOp B k)) a ∧
        |a - average (spin w h) (frame (spin w h)) b
          (fun i => ev (low 0 (frame (spin w h) i)) (sectionOp B 0))| < ε := by
  filter_upwards [projection_dual hw h hb he] with t ht B g
  exact ht _ _ (test_compatible B g)

end Flow
end HH
