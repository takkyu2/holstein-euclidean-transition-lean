module

public import Holstein.Intertwine

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {t μ D β : ℝ} {w : Edge X → ℝ} {U : Op (Basis X K)}

theorem le_partition_pos (hw : Budget w D) (hβ : 0 < β) (a : Frame w t U) (μ : ℝ) :
    Z (ham K w t μ) U β ≤ partition w t μ β := by
  unfold partition
  refine le_csSup ?_ ⟨K,U,a,rfl⟩
  exact ⟨_,by rintro _ ⟨L,V,k,rfl⟩; exact Z_geom hw k.1.1 t μ (geom_high hβ)⟩

variable [Nonempty X]

def finite (w : Edge X → ℝ) (t μ β : ℝ) (K : ℕ) :=
  Z (ham K w t μ) (frame (ham K w t μ)) β

theorem finite_eq (a : Frame w t U) (μ β : ℝ) :
    finite w t μ β K = Z (ham K w t μ) U β := by
  exact Z_eq (ham_sym ..) (complete (ham_sym ..)) (a.eigen μ) β

theorem positive_limit (hw : Budget w D) (hβ : 0 < β) (t μ : ℝ) :
    Tendsto (finite w t μ β) atTop (𝓝 (partition w t μ β)) := by
  choose R a using fun K => exists_frame K w t
  have p (k) : finite w t μ β k ≤ partition w t μ β :=
    (finite_eq (a k) μ β).trans_le (le_partition_pos hw hβ (a k) μ)
  have b : BddAbove (Set.range (finite w t μ β)) := ⟨_,Set.forall_mem_range.mpr p⟩
  have g : Monotone (finite w t μ β) := by
    intro i j h
    rw [finite_eq (a i),finite_eq (a j)]
    exact growth (a i) (a j) h μ β
  have e : partition w t μ β = ⨆ K, finite w t μ β K := by
    refine le_antisymm ?_ (ciSup_le p)
    refine csSup_le ⟨_,0,R 0,a 0,rfl⟩ ?_
    rintro _ ⟨j,V,k,rfl⟩
    exact (finite_eq k μ β).symm.trans_le (le_ciSup b j)
  rw [e]
  exact tendsto_atTop_ciSup g b

def half (w : Edge X → ℝ) (t μ β : ℝ) (K : ℕ) :=
  root (ham K w t μ) (frame (ham K w t μ)) β

omit [Nonempty X] in
theorem half_mass (w : Edge X → ℝ) (t μ β : ℝ) (K : ℕ) :
    ∑ i, mass (half w t μ β K i) = finite w t μ β K :=
  root_mass (complete (ham_sym ..)).1 _ _

omit [Nonempty X] in
theorem half_square (w : Edge X → ℝ) (t μ β : ℝ) (K : ℕ) :
    half w t μ β K * half w t μ β K = kernel (ham K w t μ) β := by
  have m : half w t μ β K = kernel (ham K w t μ) (β/2) := by
    rw [kernel,show 2*(β/2) = β by ring];rfl
  rw [m,kernel_mul (ham_sym ..),add_halves]

end Word
end HH
