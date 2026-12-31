/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumMask
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumDriver

/-! # Dipole heat response on the compactification of angular exposures -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure
namespace Spectrum

variable (a : Spectrum) (q L : ℝ)

/-- The multiplier on the first spherical harmonic. A slot at infinite
exposure contributes zero. The convention at zero momentum is immaterial. -/
def multiplier (s : ℝ) (z : Species.Momentum) :=
  if z.1 ∈ a.lost ∨ ‖z.2‖ = 0 then 0
  else Real.exp (-(2*a.k z.1 / ‖z.2‖^3)*max 0 s)

theorem mask (s : ℝ) : Mask (a.multiplier s) 1 := by
  constructor
  · have k : Measurable (fun z : Species.Momentum => a.k z.1) :=
      (measurable_of_finite (f:=a.k)).comp measurable_fst
    unfold multiplier
    apply Measurable.ite
    · exact (measurable_fst (Set.toFinite a.lost |>.measurableSet)).union
        (measurableSet_eq_fun measurable_snd.norm measurable_const)
    all_goals fun_prop
  intro z
  unfold multiplier
  split
  · simp
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (by have := a.pos z.1; positivity)) (le_max_left ..)

def kernel (s : ℝ) := (current q L).comp (a.mask s).transform

theorem kernel_contract (s : ℝ) (X : PhaseHilbert) :
    ‖a.kernel q L s X‖ ≤ ‖current q L‖ * ‖X‖ :=
  ((current q L).le_opNorm ((a.mask s).transform X)).trans (mul_le_mul_of_nonneg_left
    (((a.mask s).bound X).trans_eq (one_mul _)) (norm_nonneg _))

theorem kernel_cont {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
    {D : Set ι} {S : ι → ℝ} {U : ι → PhaseHilbert}
    (f : ContinuousOn S D) (g : ContinuousOn U D) :
    ContinuousOn (fun x => a.kernel q L (S x) (U x)) D := by
  intro x i
  have m (z : Species.Momentum) : Continuous (fun t => a.multiplier t z) := by
    unfold multiplier
    split <;> fun_prop
  exact (current q L).continuous.continuousAt.tendsto.comp
    (joint_limit (fun i => a.mask (S i)) (a.mask (S x))
      (fun z => (m z).continuousAt.tendsto.comp (f x i)) (g x i))

def applyTo (G : ℝ → PhaseHilbert) (s : ℝ) :=
  ∫ t in Ioc 0 s, a.kernel q L (s-t) (G t)

variable {L}

def slope (d₀ : BalancedPulse b W S w Λ L F hi rate) :=
  a.applyTo (chargeUnit ε) L (a.driver d₀)

def signal (d₀ : BalancedPulse b W S w Λ L F hi rate) :=
  (2:ℝ) • ∫ t in Ioc 0 1, a.slope d₀ t

theorem integrable {s : ℝ} {P : ℝ → PhaseHilbert} (c : ContinuousOn P (Icc 0 s)) :
    IntegrableOn (fun u => a.kernel q L (s-u) (P u)) (Ioc 0 s) :=
  (a.kernel_cont q L (continuous_const.sub continuous_id).continuousOn c).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem slope_cont (d₀ : BalancedPulse b W S w Λ L F hi rate) :
    ContinuousOn (a.slope d₀) (Ici 0) := by
  let f (s t : ℝ) := a.kernel (chargeUnit ε) L (s-t) (a.driver d₀ (max 0 t))
  have g : ContinuousOn (fun y : ℝ × ℝ => a.driver d₀ (max 0 y.2)) univ :=
    (driver_cont d₀ a).comp (continuous_const.max continuous_snd).continuousOn
      fun _ _ => le_max_left ..
  have c : Continuous (Function.uncurry f) := continuousOn_univ.mp <|
    a.kernel_cont _ _ (continuous_fst.sub continuous_snd).continuousOn g
  have j : Continuous (fun s => ∫ t in (0:ℝ)..s, f s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous c continuous_id'
  apply j.continuousOn.congr
  intro s p
  dsimp only
  rw [intervalIntegral.integral_of_le p,slope,applyTo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t m
  simp only [f,max_eq_right m.1.le]

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
