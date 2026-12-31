/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRange
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumLimit

/-! # Compact angular ratios without bounded fuel rates -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

structure Track (a : Spectrum) (y : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) : Prop where
  py : ∀ n, 0 < y n
  pos : ∀ n i, 0 ≤ α n i
  high : Tendsto y atTop atTop
  finite : ∀ i ∉ a.lost, Tendsto (fun n => α n i / y n) atTop (𝓝 (a.k i))
  diverge : ∀ i ∈ a.lost, Tendsto (fun n => α n i / y n) atTop atTop

theorem extract (y : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) (py : ∀ n, 0 < y n)
    (p : ∀ n i, 0 ≤ α n i)
    (t : Tendsto y atTop atTop) :
    ∃ a : Spectrum, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Track a (y ∘ φ) (α ∘ φ) := by
  let f (n : ℕ) (i : Fin 6) := ENNReal.ofReal (α n i / y n)
  obtain ⟨v,φ,k,h⟩ := CompactSpace.tendsto_subseq f
  have u := t.comp k.tendsto_atTop
  let a : Spectrum := {
    k := fun i => (v i).toReal
    lost := {i | v i = ⊤}
    pos := fun _ => ENNReal.toReal_nonneg
    zero := fun i j => by change v i = ⊤ at j; simp [j] }
  refine ⟨a,φ,k,fun n => py (φ n),fun n => p (φ n),u,?_,?_⟩
  · intro i b
    refine ((ENNReal.tendsto_toReal (show v i ≠ ⊤ from b)).comp
      (tendsto_pi_nhds.mp h i)).congr' ?_
    exact Eventually.of_forall (fun n => ENNReal.toReal_ofReal (div_nonneg (p _ _) (py _).le))
  intro i b
  change v i = ⊤ at b
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  rw [← b]
  exact tendsto_pi_nhds.mp h i

variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Rates (scale_small)

theorem Track.factor_small (h : Track a y α) :
    Tendsto (fun n => a.factor (y n) (α n)) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  by_cases j : i ∈ a.lost
  · refine (h.diverge i j).inv_tendsto_atTop.congr' ?_
    exact Eventually.of_forall fun n => by simp [Spectrum.factor,j]
  simp [Spectrum.factor,j]

theorem Track.error_small (h : Track a y α) :
    Tendsto (fun n => a.error (y n) (α n)) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  by_cases j : i ∈ a.lost
  · simp [Spectrum.error,j]
  simpa [Spectrum.error,j]
    using (h.finite i j).sub_const (a.k i)

theorem Track.active (h : Track a y α) :
    ∀ᶠ n in atTop, ∀ i ∈ a.lost, 0 < α n i := by
  rw [eventually_all]
  intro i
  by_cases j : i ∈ a.lost
  · filter_upwards [(h.diverge i j).eventually (eventually_gt_atTop 0)] with n b _
    exact (h.pos n i).lt_of_ne fun e => (by simp [← e] at b)
  exact Eventually.of_forall fun _ e => False.elim (j e)

theorem Track.near (h : Track a y α) (j : a.Pair X Y) (q L T : ℝ) (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0:ℝ) T,
      ‖current q L (pack (a.shifted X Y (y n) (α n) s)) - current q L (pack (X s))‖ ≤ η := by
  obtain ⟨B,_,l⟩ := Rates.bounded j.aux T
  let C := Real.sqrt (flowCost (charges q) L)
  have c : 0 ≤ C := Real.sqrt_nonneg _
  have u : 0 < η/(C+1) := by positivity
  filter_upwards [scale_small l h.factor_small u] with n v s m
  rw [current_pack _ _ ((j.shift_profile (y n) (α n)).test s).mem]
  refine (current_gap q L (j.lead.test s).mem (show Angular.Bound
    (a.shifted X Y (y n) (α n) s - X s) (η/(C+1)) by
      rw [Spectrum.shifted,add_sub_cancel_left]
      exact v s m)).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) u.le).trans_eq
    (div_mul_cancel₀ η (by positivity : C+1 ≠ 0))

theorem Track.jump (h : Track a y α) (j : a.Pair X Y) {f : ℝ → PhaseHilbert}
    (b : ∀ u ∈ Icc (0:ℝ) T, Angular.Bound (⇑(f u) - a.rhs X Y u) η)
    (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ Icc (0:ℝ) T,
      let V := a.shifted X Y (y n) (α n) r
      Angular.Bound (⇑(f r) - forced (a.shifted X Y (y n) (α n)) r +
        ((y n)⁻¹ • Angular.jump (Mixed.clock (α n)) δ V - lap V)) (2*η) := by
  obtain ⟨A,_,g⟩ := generator_bounded j.lead.toProfile T
  obtain ⟨B,_,d⟩ := Rates.bounded (Rates.time_profile j.aux) T
  have v : 0 < η/3 := by positivity
  filter_upwards [scale_small g h.error_small v,scale_small d h.factor_small v,
    h.high.eventually (eventually_gt_atTop 0),h.active] with n w k u l
  filter_upwards [generator_scaled (j.shift_profile (y n) (α n)) T u (h.pos n) v] with δ c s m
  dsimp only
  rw [j.difference u l]
  exact ((((b s m).add (w s m)).sub (k s m)).add (c s m)).mono (le_of_eq (by ring))
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
