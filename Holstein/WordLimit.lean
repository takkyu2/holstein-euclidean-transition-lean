module

public import Holstein.Near

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

variable {T : Type} {l : Filter T} {I : T → Type} [∀ x, Fintype (I x)]
    {M N P Q : ∀ x, COp (I x)}

def Close (l : Filter T) (M N : ∀ x, COp (I x)) : Prop :=
  ∃ a : ℝ, ∃ b : T → ℝ, Tendsto b l (𝓝 0) ∧ ∀ᶠ x in l, Near (M x) (N x) a (b x)

theorem Close.mul (m : Close l M N) (n : Close l P Q) :
    Close l (fun x => M x * P x) (fun x => N x * Q x) := by
  obtain ⟨a,b,hb,h⟩ := m
  obtain ⟨c,d,hd,g⟩ := n
  refine ⟨a*c,fun x => b x*c+a*d x,?_,?_⟩
  · simpa using (hb.mul_const c).add (hd.const_mul a)
  · filter_upwards [h,g] with x u v
    exact u.mul v

theorem Close.same (m : ∀ x, UnitBound (M x)) : Close l M M :=
  ⟨1,fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun x => Near.refl (m x).op⟩

theorem Close.rewrite (m : Close l M N) (p : ∀ x, M x = P x) (q : ∀ x, N x = Q x) :
    Close l P Q := by rwa [← funext p,← funext q]

theorem close_hs {A B : ∀ x, Op (I x)} {r : ℝ}
    (a : Tendsto (fun x => ∑ i, mass (A x i)) l (𝓝 r))
    (b : Tendsto (fun x => ∑ i, mass (B x i)) l (𝓝 r))
    (e : Tendsto (fun x => ∑ i, mass (A x i - B x i)) l (𝓝 0)) :
    Close l (fun x => complexify (A x * A x)) (fun x => complexify (B x * B x)) := by
  have u : Tendsto (fun x => hsn (complexify (A x))) l (𝓝 (√r)) := by
    simp only [hsn,hs2_real]; exact a.sqrt
  have v : Tendsto (fun x => hsn (complexify (B x))) l (𝓝 (√r)) := by
    simp only [hsn,hs2_real]; exact b.sqrt
  have p := e.sqrt.mul (u.add v)
  rw [sqrt_zero,zero_mul] at p
  refine ⟨(√r+1)*(√r+1),_,p,?_⟩
  filter_upwards [u.eventually_le_const (lt_add_one _),v.eventually_le_const (lt_add_one _)]
    with x h g
  exact near_square _ _ h g

variable [∀ x, DecidableEq (I x)]

theorem Close.tends (m : Close l M N) :
    Tendsto (fun x => dist (trace (M x)) (trace (N x))) l (𝓝 0) := by
  obtain ⟨a,b,hb,h⟩ := m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => dist_nonneg) (h.mono fun _ e => e.distance)

theorem close_product {J : Type} (u v : ∀ x, J → COp (I x)) (q : List J)
    (h : ∀ y ∈ q, Close l (fun x => u x y) (fun x => v x y)) :
    Close l (fun x => (q.map (u x)).prod) (fun x => (q.map (v x)).prod) := by
  induction q with
  | nil => simp only [List.map_nil,List.prod_nil]; exact Close.same fun _ => unit_id
  | cons y q ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (h y (by simp)).mul (ih fun j h' => h j (List.mem_cons_of_mem _ h'))

end Word
end HH
