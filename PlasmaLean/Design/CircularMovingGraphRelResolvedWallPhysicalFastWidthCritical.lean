/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthRatio

/-! # Attainment of the least admissible physical width -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

/-- The exact width threshold in kinetic coordinates. At a zero of the even
part the quotient is interpreted as zero. Compatibility below proves that
the dipole vanishes at every such zero. -/
def critical (m : Mixture) (q : ℝ) (d : Data) (r : ℝ) :=
  ⨆ p, r * |dipole m q d p| / center m q d p

variable {m : Mixture} {d : Data} {w₀ : ℝ}

theorem Fits.center_nonneg (f : Fits m q d r w₀) (p : 0 ≤ r) (a : 0 < w₀)
    (z : Species.Phase) : 0 ≤ center m q d z :=
  nonneg_of_mul_nonneg_right ((mul_nonneg p (abs_nonneg _)).trans (f z)) a

theorem Fits.compatible (f : Fits m q d r w₀) (p : 0 < r)
    (z : Species.Phase) (e : center m q d z = 0) : dipole m q d z = 0 := by
  have j := f z
  rw [e,mul_zero] at j
  exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right j p)

theorem Fits.upper (f : Fits m q d r w₀) (p : 0 < r) (a : 0 < w₀) (w : ℝ)
    (j : Fits m q d r w) (v : 0 ≤ w) : critical m q d r ≤ w := by
  refine ciSup_le fun z => ?_
  rcases (f.center_nonneg p.le a z).eq_or_lt with e|e
  · rwa [← e,_root_.div_zero]
  exact (div_le_iff₀ e).mpr (j z)

theorem Fits.attained (f : Fits m q d r w₀) (p : 0 < r) (a : 0 < w₀) :
    Fits m q d r (critical m q d r) := by
  have bd : BddAbove (Set.range (fun z => r * |dipole m q d z| / center m q d z)) := by
    refine ⟨w₀,?_⟩
    rintro _ ⟨z,rfl⟩
    dsimp only
    rcases (f.center_nonneg p.le a z).eq_or_lt with e|e
    · rw [← e,_root_.div_zero]
      exact a.le
    exact (div_le_iff₀ e).mpr (f z)
  intro z
  rcases (f.center_nonneg p.le a z).eq_or_lt with e|e
  · rw [f.compatible p z e.symm,← e,abs_zero,mul_zero,mul_zero]
  exact (div_le_iff₀ e).mp (le_ciSup bd z)

theorem Fits.iff (f : Fits m q d r w₀) (p : 0 < r) (a : 0 < w₀)
    (v : 0 ≤ w) : Fits m q d r w ↔ critical m q d r ≤ w :=
  ⟨fun j => f.upper p a _ j v, fun h z => (f.attained p a z).trans
    (mul_le_mul_of_nonneg_right h (f.center_nonneg p.le a z))⟩

theorem Fits.positive (f : Fits m q d r w₀) (p : 0 < r) (a : 0 < w₀)
    (z : Species.Phase) (j : dipole m q d z ≠ 0) : 0 < critical m q d r :=
  pos_of_mul_pos_left ((mul_pos p (abs_pos.mpr j)).trans_le (f.attained p a z))
    (f.center_nonneg p.le a z)

theorem Fits.bounds (f : Fits m q d r w₀) (p : 0 < r) (a : 0 < w₀) :
    critical m q d r ∈ Icc (0:ℝ) w₀ := by
  refine ⟨?_,f.upper p a _ f a.le⟩
  by_cases j : ∀ z, dipole m q d z = 0
  · simp [critical,j]
  obtain ⟨z,hz⟩ := not_forall.mp j
  exact (f.positive p a z hz).le

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
