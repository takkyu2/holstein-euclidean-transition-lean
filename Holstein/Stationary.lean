module

public import Holstein.Disks

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {A B : Spin} {D c h y : ℝ}

theorem cold_hyp (hc : 1000000 ≤ c) (hy : c / 64 ≤ y) :
    1023/1024 < tanh y ∧ c * (1-tanh y ^ 2) < 1/16 := by
  have hp : 0 < c := by linarith
  have ht : 0 < y := by linarith
  have h1 : 128 * c < exp (2 * y) := by
    rw [two_mul,exp_add]
    have he := add_one_le_exp y
    nlinarith [mul_le_mul_of_nonneg_left hy ht.le, mul_le_mul_of_nonneg_left hy hp.le,
      mul_le_mul_of_nonneg_left hc hp.le]
  have e : c * (1 - tanh y) < 1/64 := by
    have b := hyp_lower y
    rw [exp_neg,← div_eq_mul_inv] at b
    have g : c * (2/exp (2*y)) < 1/64 := by
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_left (by linarith : 1-tanh y ≤ 2/exp (2*y)) hp.le).trans_lt g
  constructor
  · by_contra! f
    nlinarith
  nlinarith [mul_nonneg hp.le (sq_nonneg (1 - tanh y))]

theorem Minimizes.field_lower (m : Minimizes D c h A B) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) : 1/64 ≤ len (field D h B) := by
  have e := m.le_pole
  rw [field_form] at e
  have est : (entropy (len A) + entropy (len B))/c ≤ 1/64 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [m.1.ent.2,m.2.1.ent.2]
  have u := mul_le_mul_of_nonneg_right m.1.len_le (len_nonneg (field D h B))
  have v := mul_le_mul_of_nonneg_left m.2.1.fst.2 hh.1
  linarith only [e,est,u,v,hh.2,dot_le A (field D h B)]

theorem Minimizes.best (m : Minimizes D c h A B) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) :
    len A = tanh (c * len (field D h B)) ∧
    dot A (field D h B) = len A * len (field D h B) := by
  have hp : 0 < c := by linarith
  let F := field D h B
  have hn : 0 < len F := by linarith [show 1/64 ≤ len F from m.field_lower hc hh]
  obtain ⟨T,ht,he,hd⟩ := spin_trial hp hn (show 0 ≤ F.2 from m.2.1.1)
  have u := m.2.2 T B ht m.2.1
  rw [field_form,field_form,hd] at u
  have p : score (c * len F) (len T) ≤ c * dot A F + entropy (len A) := by
    field_simp at u
    unfold score
    dsimp only [F] at *
    linarith
  rw [he] at p
  have b := mul_le_mul_of_nonneg_left (dot_le A F) hp.le
  have q : score (c * len F) (tanh (c * len F)) ≤ score (c * len F) (len A) := by
    unfold score at *
    linarith
  have eq : len A = tanh (c * len F) := by
    by_contra ne
    exact (score_strict _ ⟨by linarith [len_nonneg A],m.1.len_le⟩ ne).not_ge q
  refine ⟨eq,(dot_le A F).antisymm ?_⟩
  rw [← eq] at p
  unfold score at p
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem Minimizes.large (m : Minimizes D c h A B) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) : 1023/1024 < len A := by
  rw [(m.best hc hh).1]
  exact (cold_hyp hc (by nlinarith [m.field_lower hc hh] :
    c/64 ≤ c * len (field D h B))).1

theorem Minimizes.stationary (m : Minimizes D c h A B) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) :
    ∃ s : ℝ, 0 < s ∧ 4 < c*s ∧ len A = radius (c*s) ∧
      s * A.1 = h - D*B.1 ∧ s * A.2 = B.2 := by
  have hp : 0 < c := by linarith
  have ha : 0 < len A := by linarith [m.large hc hh]
  let F := field D h B
  have hu : 1/64 ≤ len F := m.field_lower hc hh
  have hb : 0 < len F := by linarith
  obtain ⟨he,hd⟩ := m.best hc hh
  obtain ⟨u,v⟩ := dot_eq hd
  let s := len F / len A
  have hs : 0 < s := div_pos hb ha
  have es : s * len A = len F := div_mul_cancel₀ _ ha.ne'
  have ht : 4 < c*s := by
    have w : 1/64 ≤ s := by nlinarith [m.1.len_le]
    nlinarith
  refine ⟨s,hs,ht,?_,?_,?_⟩
  · have er : c*len F = root (c*s) := by
      apply root_unique (mul_pos hp hb) ht
      rw [← he,mul_assoc,es]
    exact he.trans (congrArg tanh er)
  · change s * A.1 = F.1
    apply mul_left_cancel₀ ha.ne'
    change len F * A.1 = len A * F.1 at u
    rw [← mul_assoc,mul_comm (len A),es,u]
  change s * A.2 = F.2
  apply mul_left_cancel₀ ha.ne'
  change len F * A.2 = len A * F.2 at v
  rw [← mul_assoc,mul_comm (len A),es,v]

end Cell
end HH
