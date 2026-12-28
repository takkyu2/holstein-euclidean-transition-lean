module

public import Holstein.ShiftZ
public import Holstein.TypesZ

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace HH
namespace Cell


variable {D c h H : ℝ} {A B : Spin}

theorem winner_axial (m : Minimizes D c h A B) (hD : D ∈ Icc (7:ℝ) 8)
    (hc : 1000000 ≤ c) (hh : h ∈ Icc 0 (D-1/32)) (ha : A.2 = 0) (hb : B.2 = 0)
    (hab : (A.1,B.1) ∈ corners) :
    A = pole (bestPole D c h).1 ∧ B = pole (bestPole D c h).2 := by
  have ae : A = pole A.1 := Prod.ext rfl ha
  have be : B = pole B.1 := Prod.ext rfl hb
  have q : win D c h (A.1,B.1) := by
    refine ⟨hab,fun u hu => ?_⟩
    obtain ⟨v,w⟩ := corners_valid hu
    have e := m.2.2 _ _ v w
    rw [ae,be] at e
    exact e
  rw [← win.unique hD hc hh q]
  exact ⟨ae,be⟩

theorem axial_cost (e : Axial (bestPole D c h) A B) :
    Valid A ∧ Valid B ∧ freeCell D c h A B = polar D c h := by
  obtain ⟨p,q⟩ := corners_valid (best_win D c h).1
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨p,q,rfl⟩
  exact ⟨q,p,free_symm ..⟩

theorem Minimizes.identify (m : Minimizes D c h A B) (hD : D ∈ Icc (7:ℝ) 8)
    (hc : 1000000 ≤ c) (hh : h ∈ Icc 0 (D-1/32)) :
    (Axial (bestPole D c h) A B ∧ freeCell D c h A B = polar D c h ∧ 0 ≤ gap D c h) ∨
    (A = latitude D h (radius c) ∧ B = latitude D h (radius c) ∧
      freeCell D c h A B = paired D c h ∧ gap D c h ≤ 0) := by
  have p := paired_eq hD hc hh
  unfold gap
  rcases m.branches hD hc hh with ⟨ha,hb,t⟩|⟨a,b⟩
  · have e : Axial (bestPole D c h) A B := by
      rcases t with t|t
      · exact Or.inl (winner_axial m hD hc hh ha hb t)
      exact Or.inr (winner_axial m.swap hD hc hh hb ha t).symm
    have f := (axial_cost e).2.2
    have v := (latitude_len hD hc hh).1
    exact Or.inl ⟨e,f,sub_nonneg.mpr (f.symm.le.trans ((m.2.2 _ _ v v).trans_eq p))⟩
  have f : freeCell D c h A B = paired D c h := by rw [a,b,p]
  obtain ⟨u,v⟩ := corners_valid (best_win D c h).1
  exact Or.inr ⟨a,b,f,sub_nonpos.mpr (f.symm.le.trans (m.2.2 _ _ u v))⟩

theorem full_classification (hD : D ∈ Icc (7:ℝ) 8) (hc : 1000000 ≤ c)
    (hh : h ∈ Icc 0 (D-1/32)) (e : gap D c H = 0)
    (l : ∀ x ∈ Ico 0 H, 0 < gap D c x) (r : ∀ y ∈ Ioi H, gap D c y < 0) :
    Minimizes D c h A B ↔ (h ≤ H ∧ Axial (bestPole D c h) A B) ∨
      (H ≤ h ∧ A = latitude D h (radius c) ∧ B = latitude D h (radius c)) := by
  constructor
  · intro m
    rcases m.identify hD hc hh with ⟨a,_,f⟩|⟨a,b,_,f⟩
    · exact Or.inl ⟨le_of_not_gt (fun hu => f.not_gt (r h hu)),a⟩
    exact Or.inr ⟨le_of_not_gt (fun hu => f.not_gt (l h ⟨hh.1,hu⟩)),a,b⟩
  intro p
  obtain ⟨X,Y,m⟩ := exists_minimum D c h
  have q := m.identify hD hc hh
  have b : freeCell D c h X Y = polar D c h ∨ freeCell D c h X Y = paired D c h :=
    q.imp (fun u => u.2.1) (fun u => u.2.2.1)
  rcases p with ⟨hx,u⟩|⟨hx,rfl,rfl⟩
  · obtain ⟨va,vb,f⟩ := axial_cost u
    have j : 0 ≤ gap D c h := hx.eq_or_lt.elim (fun v => (v.symm ▸ e).ge)
      (fun v => (l h ⟨hh.1,v⟩).le)
    refine ⟨va,vb,fun U V hu hv => f.le.trans (le_trans ?_ (m.2.2 _ _ hu hv))⟩
    exact b.elim (fun a => a.ge) (fun a => (sub_nonneg.mp j).trans_eq a.symm)
  have t := (latitude_len hD hc hh).1
  have j : gap D c h ≤ 0 := hx.eq_or_lt.elim (fun v => (v ▸ e).le) (fun v => (r h v).le)
  refine ⟨t,t,fun U V hu hv => (paired_eq hD hc hh).le.trans (le_trans ?_ (m.2.2 _ _ hu hv))⟩
  exact b.elim (fun a => (sub_nonpos.mp j).trans_eq a.symm) (fun a => a.ge)

end Cell
end HH
