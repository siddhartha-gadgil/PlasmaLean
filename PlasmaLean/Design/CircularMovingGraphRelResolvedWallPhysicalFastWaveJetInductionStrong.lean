/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionCurl

/-! # Strong continuity of the induced Maxwell generator -/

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
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

theorem strong_support {f : ℝ≥0∞ → Space → MaxwellGroup.Fiber}
    {D : Set Space} (k : IsCompact D) (e : ∀ u x, x ∉ D → f u x = 0)
    (c : Continuous (Function.uncurry f)) (m : ∀ u, MemLp (f u) 2 volume) :
    Continuous (fun u => (m u).toLp (f u)) := by
  rw [continuous_iff_continuousAt]
  intro a
  let U u := (m u).toLp (f u)
  have j : Continuous (fun u => ∫ x in D, ‖f u x - f a x‖^2) := by
    exact continuous_parametric_integral_of_continuous
      ((c.sub (c.comp (continuous_const.prodMk continuous_snd))).norm.pow 2) k
  have b (u : ℝ≥0∞) :
      ‖U u - U a‖ = Real.sqrt (∫ x in D, ‖f u x - f a x‖^2) := by
    apply Eq.trans (Real.sqrt_sq (norm_nonneg _)).symm
    apply congrArg Real.sqrt
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x n => by rw [e _ x n,e _ x n,sub_zero,norm_zero]; norm_num)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U u) (U a),(m u).coeFn_toLp,(m a).coeFn_toLp]
      with x q r s
    rw [real_inner_self_eq_norm_sq,q,Pi.sub_apply,show U u x = _ from r,show U a x = _ from s]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have p := j.sqrt.tendsto a
  change Tendsto (fun u => ‖U u - U a‖) (𝓝 a) (𝓝 0)
  simp_rw [b]
  simpa only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,integral_zero,Real.sqrt_zero] using p

theorem curl_mem (a : TestProfile X) (q : ℝ) (i : Fin 6) (u : ℝ≥0∞) :
    MemLp (curlFull (impressed X q i u)) 2 volume := by
  have k := (a.compact.isCompact.image continuous_fst).of_isClosed_subset
    (isClosed_tsupport _) (impressed_support a q i u)
  have z := curl_reg (impressed_diff a q i u) k
  exact (((z 0).1.add (z 1).1).add (z 2).1).memLp_of_hasCompactSupport
    (((z 0).2.add (z 1).2).add (z 2).2)

/-- Maxwell generator of the release dipole at exposure u, extended to
the completely damped packet. -/
def induced (i : Fin 6) (u : ℝ≥0∞) :=
  (curl_mem (packet_test l) q i u).toLp _

theorem induced_cont (i : Fin 6) : Continuous (induced l i) :=
  strong_support (f:=fun u => curlFull (impressed (packet l) q i u))
    ((packet_test l).compact.isCompact.image continuous_fst)
    (fun u _ g => curl_zero (fun h => g (impressed_support (packet_test l) q i u h)))
    (curl_joint (packet_test l) q i) (curl_mem (packet_test l) q i)

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
