/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetDriveTrack

/-! # Fixed-geometry electromagnetic response after the exact angular profile -/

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

open Onset.Relaxation
variable {G : ℝ → PhaseHilbert} {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

/-- Coefficient of the regular part of the Maxwell field in units of
physical launch time squared. -/
def term (a : Spectrum) (q L : ℝ) (G : ℝ → PhaseHilbert) :=
  -(∫ s in Ioc (0:ℝ) 1, a.applyTo q L G s)

theorem scaled (U : ℝ → MaxwellGroup.State) (c : ContinuousOn U (Ici 0))
    {z : ℝ} (p : 0 < z) :
    IntervalIntegrable (fun s => z⁻¹ • U (z*s)) volume 0 (1/z) ∧
    (1/z)⁻¹ • (∫ s in (0:ℝ)..(1/z), z⁻¹ • U (z*s)) =
      (1/z) • (∫ s in Ioc (0:ℝ) 1, U s) := by
  constructor
  · have m : ContinuousOn (fun s => U (z*s)) (Icc 0 (1/z)) :=
      c.comp (continuous_const.mul continuous_id').continuousOn
        (fun _ h => mul_nonneg p.le h.1)
    exact (ContinuousOn.intervalIntegrable_of_Icc (one_div_pos.mpr p).le
      ((continuousOn_const (c:=z⁻¹)).smul m))
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_comp_mul_left U p.ne',
    mul_zero,mul_one_div,div_self p.ne',intervalIntegral.integral_of_le zero_le_one,
    one_div,inv_smul_smul₀ (inv_pos.mpr p).ne']

theorem Track.maxwell (d₀ : Loaded b W S w Λ)
    (h : Track a y α) (hG : Tracks d₀ L hi G y α)
    (cg : ContinuousOn G (Ici 0)) (hL : b.Q ≤ L)
    (k : ∀ i : Fin 6, i = 0 ∨ i = 2 → Tendsto (fun n => α n i / y n) atTop (𝓝 0))
    (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ {K'} (r : Physical d₀ L hi (α n) K'),
      ‖((1/y n)^2)⁻¹ • regular r (1/y n) - term a (chargeUnit ε) L G‖ ≤ η := by
  filter_upwards [h.propagate d₀ hG cg hL k p] with n f _ r
  let t := 1/y n
  have pt : 0 < t := one_div_pos.mpr (h.py n)
  let A := a.applyTo (chargeUnit ε) L G
  have i : IntervalIntegrable (Relaxation.deficit d₀.profile.data (α n)) volume 0 t :=
    (interval d₀.profile.data 0 (h.pos n 0) pt.le).add
      (interval d₀.profile.data 2 (h.pos n 2) pt.le)
  obtain ⟨g,b⟩ := scaled A (slope_cont a _ _ cg) (h.py n)
  have e := propagated_error pt
    (r.evolution.whole.timeInt.neg.intervalIntegrable.sub intervalIntegrable_const)
    (i.sub g) (f r)
  rw [intervalIntegral.integral_sub i g,smul_sub,← profile_scaled d₀.profile.data pt (h.pos n),
    show t = 1/y n from rfl,b] at e
  change ‖(t^2)⁻¹ • regular r t - term a (chargeUnit ε) L G‖ ≤ η
  have u : ‖velocity r t - (Relaxation.profile d₀.profile.data (α n 0*t) (α n 2*t) -
      t • (∫ s in Ioc (0:ℝ) 1, A s))‖ ≤ η*t := by
    rw [velocity_eq r pt.le]
    exact e
  have z := mul_le_mul_of_nonneg_left u pt.le
  nth_rw 1 [← Real.norm_of_nonneg pt.le] at z
  rw [← norm_smul,smul_sub,velocity,smul_inv_smul₀ pt.ne',smul_sub,← sub_add,
    smul_smul,← sq] at z
  rw [term,← inv_smul_smul₀ (pow_ne_zero 2 pt.ne') (-(∫ s in Ioc (0:ℝ) 1, A s)),
    ← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < t^2),smul_neg,sub_neg_eq_add,
    show t^2 * η = t*(η*t) by ring]
  exact z
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
