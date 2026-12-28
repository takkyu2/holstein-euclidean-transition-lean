module

public import Holstein.Exclude

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {D c h s t u v : ℝ} {A B : Spin}

theorem large_D (hD : D ∈ Icc (7:ℝ) 8) : 1 < D := by linarith [hD.1]

theorem axial_gap (hD : D ∈ Icc (7:ℝ) 8) (hh : h ∈ Icc 0 (D-1/32))
    (hu : 1023/1024 ≤ u) : 1/64 ≤ D*u-h := by
  nlinarith [hD.1,hD.2,hh.2]

theorem scale_le_one (hD : 1 < D) (hc : 0 < c)
    (m : Minimizes D c h A B) (ha : 0 < A.2)
    (ps : 0 < s) (ra : len A = radius (c*s)) (aa : s*A.1 = h-D*B.1) (pa : s*A.2 = B.2)
    (ht : 4 < c*t) (rb : len B = radius (c*t)) (ab : t*B.1 = h-D*A.1) (pb : t*B.2 = A.2) :
    s ≤ 1 := by
  have e : t = 1 / s := by
    rw [eq_div_iff ps.ne']
    apply mul_right_cancel₀ ha.ne'
    rw [mul_assoc,pa,pb,one_mul]
  by_contra! hs
  rw [e,show c*(1/s) = c/s by ring] at ht rb
  rw [e] at ab
  exact noncollinear_exclusion hD hc m ha hs ht ra rb aa ab pa

theorem identical (a : len A = radius c) (p : 0 ≤ A.2)
    (b : A.1 = axisA D h 1) (hd : 1 < D) :
    A = latitude D h (radius c) := by
  have h0 : 0 < D^2-1 := by nlinarith
  have h1 : 0 < D+1 := by linarith
  have e : A.1 = h/(D+1) := by
    rw [b,axisA,inv_one]
    field_simp
    ring
  apply Prod.ext
  · exact e
  change A.2 = √(radius c ^ 2-(h/(D+1))^2)
  rw [← a,← e,len_sq,add_sub_cancel_left,sqrt_sq p]

theorem Minimizes.transverse (m : Minimizes D c h A B)
    (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) (ha : 0 < A.2) :
    A = latitude D h (radius c) ∧ B = latitude D h (radius c) := by
  obtain ⟨s,ps,hs,ra,aa,pa⟩ := m.stationary hc hh
  obtain ⟨t,pt,ht,rb,ab,pb⟩ := m.swap.stationary hc hh
  have hb : 0 < B.2 := pa ▸ mul_pos ps ha
  have d := large_D hD
  have c0 : 0 < c := by linarith
  have ls := scale_le_one d c0 m ha ps ra aa pa ht rb ab pb
  have lt := scale_le_one d c0 m.swap hb pt rb ab pb hs ra aa pa
  have es : s = 1 := by nlinarith
  have et : t = 1 := by nlinarith
  subst s
  subst t
  rw [mul_one] at ra rb
  have a := (solve_axes d (by norm_num : (0:ℝ)<1) aa (by simpa using ab :
    (1:ℝ)/1*B.1 = h-D*A.1)).1
  have b := (solve_axes d (by norm_num : (0:ℝ)<1) ab (by simpa using aa :
    (1:ℝ)/1*A.1 = h-D*B.1)).1
  exact ⟨identical ra ha.le a d,identical rb hb.le b d⟩

def corners : Set (ℝ × ℝ) := Icc (1023/1024:ℝ) 1 ×ˢ Icc (-1:ℝ) (-1023/1024)

theorem axial_sign (hD : D ∈ Icc (7:ℝ) 8) (hh : h ∈ Icc 0 (D-1/32))
    (hu : 1023/1024 < |u|) (hv : 1023/1024 < |v|)
    (eu : u ∈ Icc (-1:ℝ) 1) (ev : v ∈ Icc (-1:ℝ) 1)
    (ps : 0 < s) (a : s*u = h-D*v) :
    (u,v) ∈ corners ∨ (v,u) ∈ corners := by
  rcases lt_abs.mp hv with l|l
  · have j := axial_gap hD hh l.le
    have q : u < 0 := by nlinarith
    rw [abs_of_neg q] at hu
    exact Or.inr ⟨⟨l.le,ev.2⟩,⟨eu.1,by linarith⟩⟩
  have q : 0 < u := by
    have t : D*v < 0 := mul_neg_of_pos_of_neg (by linarith [hD.1]) (by linarith)
    nlinarith [hh.1]
  rw [abs_of_pos q] at hu
  exact Or.inl ⟨⟨hu.le,eu.2⟩,⟨ev.1,by linarith⟩⟩

theorem Minimizes.branches (m : Minimizes D c h A B) (hD : D ∈ Icc (7:ℝ) 8)
    (hc : 1000000 ≤ c) (hh : h ∈ Icc 0 (D-1/32)) :
    (A.2 = 0 ∧ B.2 = 0 ∧ ((A.1,B.1) ∈ corners ∨ (B.1,A.1) ∈ corners)) ∨
    (A = latitude D h (radius c) ∧ B = latitude D h (radius c)) := by
  rcases m.1.1.eq_or_lt with ha|ha
  · obtain ⟨s,ps,_,_,aa,pa⟩ := m.stationary hc hh
    have hb : B.2 = 0 := by rw [← pa,← ha,mul_zero]
    have a := m.large hc hh
    have b := m.swap.large hc hh
    rw [len,← ha,zero_pow (by decide : 2 ≠ 0),add_zero,sqrt_sq_eq_abs] at a
    rw [len,hb,zero_pow (by decide : 2 ≠ 0),add_zero,sqrt_sq_eq_abs] at b
    exact Or.inl ⟨ha.symm,hb,axial_sign hD hh a b m.1.fst m.2.1.fst ps aa⟩
  exact Or.inr (m.transverse hD hc hh ha)

end Cell
end HH
