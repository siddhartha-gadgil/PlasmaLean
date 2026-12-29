/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureGain
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureLaws

/-! # A change of aperture preserving each full regularized history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}

open Pulse.Aperture

namespace StoppedRun

variable {A F D M Λ tol δ : ℝ} {d : 0 ≤ M} {hi : Collision.A+7000 ≤ F}
    {hd : Collision.A+7000 ≤ D}
    {h : ∀ i, Measurable (rate i)} {k : MaxwellGroup.Kernel}
    (r : StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ d F hi) Λ k h δ tol)
    (s : Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P ((Sensors.radial _ d D hd).theta a.p) ((Sensors.radial _ d D hd).gain a.p P)))
    (fl : L ≤ F) (cap : P.A + T*N ≤ M)
    (endTime : r.time = T) (wide : A ≤ D)
    (support : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, A < ‖z.2.2‖ → r.f t z = 0)
include fl cap endTime wide support

theorem gain_change (t : ℝ) (ht : t ∈ Icc 0 T) :
    r.source.gain h δ t (r.f t) = s.gain h δ t (r.f t) :=
  equal_gain r.source s ((r.full.evolution.box t ht).mono
    ((add_le_add_right (mul_le_mul_of_nonneg_right ht.2 s.safe.growth) _).trans cap))
    (r.full.fuel t ht) (r.support t (endTime.symm ▸ ht)) fl
    ((support t ht).mono fun _ b m => b (lt_of_not_ge fun q => m (mem_closedBall_zero_iff.mpr q)))
    wide t

theorem pulse_change :
    Pulse s h masses masses_pos k p r.D δ (Λ*R) r.w r.u₀ r.u r.f := by
  have b := r.full.evolution
  refine ⟨⟨⟨b.equation.cont,?_⟩,b.field,b.box⟩,r.full.fuel,r.full.location,r.full.constraints⟩
  intro t ht
  rw [b.equation.equation t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro l hl
  dsimp only
  rw [r.gain_change s fl cap endTime wide support l (uIcc_subset_Icc ⟨le_rfl,p⟩ ht hl)]

theorem raw_change :
    Pulse.Uncut a.p P (s.prefix r.le) h δ (prefixHistory r.le r.u) r.f r.w r.u₀ := by
  refine ⟨fun t ht => ?_,r.raw.2⟩
  have g : (r.source.prefix r.le).gain h δ t (r.f t) = (s.prefix r.le).gain h δ t (r.f t) :=
    r.gain_change s fl cap endTime wide support t (Icc_subset_Icc_right r.le ht)
  have j := r.raw.1 t ht
  rw [Pulse.ExactAt,Source.net,g] at j
  exact j

/-- Preserve the field, phase densities, launch, smoothing parameters,
stopping rule and all physical equations while changing the observer. -/
def withAperture : StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ d D hd) Λ k h δ tol where
  w := r.w
  u₀ := r.u₀
  base := r.base
  nominal := r.nominal
  prepared := r.prepared
  relative := r.relative
  D := r.D
  background := r.background
  source := s
  u := r.u
  f := r.f
  full := r.pulse_change s fl cap endTime wide support
  time := r.time
  pos := r.pos
  le := r.le
  pulse := (r.pulse_change s fl cap endTime wide support).prefix r.pos.le r.le
  stop := r.stop
  support := r.support
  sensors := (Sensors.radial _ d D hd).follows_of_pulse a.p P s.safe.growth
    ((add_le_add_right (mul_le_mul_of_nonneg_right r.le s.safe.growth) _).trans cap)
    ((r.pulse_change s fl cap endTime wide support).prefix r.pos.le r.le)
  raw := r.raw_change s fl cap endTime wide support

end StoppedRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
