/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeSmooth

/-! # Orthogonality of a weakly closed compact one-form and a solenoidal field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

open MaxwellGroup RelBackground NormedSpace
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species

variable {P B : Space → Space}

/-- Regularized closed forms have compactly supported potentials. -/
theorem WeakClosed.orthogonal_smooth (h : WeakClosed P) (m : MemLp P 2 volume)
    (p : HasCompactSupport P) (k : MaxwellGroup.Kernel)
    (s : WeakSolenoidal univ B) :
    (∫ x, ⟪(incident m k).val 0 x,B x⟫) = 0 := by
  obtain ⟨f,c,a,d⟩ := compact_primitive ((incident_smooth m k 0).of_le (by simp))
    (support_smooth m p k) (h.smooth m k)
  have e := (s f c a (subset_univ _)).2
  simp_rw [d] at e
  exact e

/-- Compact support is imposed only on the one-form. Both fields are in L².
The other field may have jumps in its tangential components. -/
theorem WeakClosed.orthogonal (h : WeakClosed P) (m : MemLp P 2 volume)
    (p : HasCompactSupport P) (s : WeakSolenoidal univ B) (b : MemLp B 2 volume) :
    (∫ x, ⟪P x,B x⟫) = 0 := by
  let L := readB.compLpL 2 (volume : Measure Space)
  let A := coilState m
  let R := fun n : ℕ => (↑n+1:ℝ)⁻¹
  have pos (n) : 0 < R n := by unfold R; positivity
  let k := fun n => Kernel.regularizer (pos n)
  have lim : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.congr
    (fun n => by simp [R])
  have z := Kernel.blend_tendsto (k := k) (fun n => Kernel.regularizer_unit (pos n)) lim
    (tendsto_const_nhds (x := A))
  have a : (∫ x, ⟪P x,B x⟫) = ⟪L A,b.toLp B⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [readB.coeFn_compLp A,coil_ae m,b.coeFn_toLp] with x q r t
    change (L A) x = readB (A x) at q
    rw [q,r,read_magnetic,t]
  have zz : Tendsto (fun n => ⟪L ((k n).blend A),b.toLp B⟫) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr
    intro n
    rw [L2.inner_def,← h.orthogonal_smooth m p (k n) s]
    apply integral_congr_ae
    filter_upwards [readB.coeFn_compLp ((k n).blend A),(k n).blend_observe A,b.coeFn_toLp]
      with x q r t
    change (L ((k n).blend A)) x = readB ((k n).blend A x) at q
    rw [q,r,t]
    rfl
  exact a.trans (tendsto_nhds_unique ((L.continuous.continuousAt.tendsto.comp z).inner (𝕜 := ℝ)
    tendsto_const_nhds) zz)

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
