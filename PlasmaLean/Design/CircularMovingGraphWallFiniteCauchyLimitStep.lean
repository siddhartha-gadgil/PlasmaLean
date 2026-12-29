/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitMesh

/-! # A discrete mean value estimate across time zero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

variable {z v : ℤ → ℝ} {S : Set ℝ} {k l : ℤ} {b : ℝ}

/-- An increment can use the rate at either endpoint. This permits the
two one-sided schemes to meet at time zero. -/
def Evolves (h : ℝ) (z v : ℤ → ℝ) :=
  ∀ k : ℤ, ∃ j ∈ Icc k (k+1), z (k+1) - z k = h^2 * v j

private theorem Evolves.ordered (e : Evolves h z v) (o : S.OrdConnected)
    (bound : ∀ j, node h j ∈ S → |v j - b| ≤ C)
    (hk : node h k ∈ S) (hl : node h l ∈ S) (d : k ≤ l) :
    |z l - z k - (node h l - node h k)*b| ≤ C * (node h l - node h k) := by
  induction l using Int.inductionOn' (b := k) with
  | zero => simp
  | pred j le _ => omega
  | succ j le ih =>
    have hj : node h j ∈ S := o.out hk hl
      ⟨node_mono h le,node_mono h (by omega)⟩
    obtain ⟨i,hi,g⟩ := e j
    have a := bound i (o.out hj hl ⟨node_mono h hi.1,node_mono h hi.2⟩)
    have m : |h^2*(v i-b)| ≤ h^2*C := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg h)]
      exact mul_le_mul_of_nonneg_left a (sq_nonneg h)
    have n : node h (j+1) = node h j + h^2 := by
      simp only [node,Int.cast_add,Int.cast_one,add_mul,one_mul]
    rw [n,show z (j+1) = z j + h^2*v i by linarith,
      show z j + h^2*v i - z k - (node h j + h^2 - node h k)*b =
        (z j-z k-(node h j - node h k)*b) + h^2*(v i-b) by ring]
    exact (abs_add_le _ _).trans (by linarith [ih hj le])

theorem Evolves.estimate (e : Evolves h z v) (o : S.OrdConnected)
    (bound : ∀ j, node h j ∈ S → |v j - b| ≤ C)
    (hk : node h k ∈ S) (hl : node h l ∈ S) :
    |z l - z k - (node h l - node h k)*b| ≤ C * |node h l - node h k| := by
  rcases le_total k l with d|d
  · rw [abs_of_nonneg (sub_nonneg.mpr (node_mono h d))]
    exact e.ordered o bound hk hl d
  · rw [show z l - z k - (node h l - node h k)*b =
        -(z k - z l - (node h k - node h l)*b) by ring,
      abs_neg,abs_sub_comm (node h l),abs_of_nonneg (sub_nonneg.mpr (node_mono h d))]
    exact e.ordered o bound hl hk d

theorem Evolves.lipschitz (e : Evolves h z v)
    (bound : ∀ j : ℤ, |(j:ℝ)| * h^2 ≤ T → |v j| ≤ C)
    (hk : |(k:ℝ)| * h^2 ≤ T) (hl : |(l:ℝ)| * h^2 ≤ T) :
    |z l - z k| ≤ C * |node h l - node h k| := by
  have m (j : ℤ) : node h j ∈ Icc (-T) T ↔ |(j:ℝ)| * h^2 ≤ T := by
    rw [mem_Icc,← abs_le,node,abs_mul,abs_of_nonneg (sq_nonneg h)]
  simpa only [mul_zero,sub_zero] using e.estimate (b := 0) ordConnected_Icc
    (fun j hj => by simpa using bound j ((m j).mp hj)) ((m k).mpr hk) ((m l).mpr hl)

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
