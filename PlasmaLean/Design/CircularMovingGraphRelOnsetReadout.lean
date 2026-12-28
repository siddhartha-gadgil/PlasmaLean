/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetVolume
public import PlasmaLean.Design.CircularMovingGraphRelOnsetRays

/-! # Read the actual power meter at every radius and every pulse time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Device


variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Grey Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}



/-- Conservation on the illuminated part of the actual metering cut,
in joules. The final term is the integrated heat supply from that cut
of the revised auxiliary meter. -/
theorem boost_meter (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ)
    (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
    (ht : t ∈ Retain.I) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let m := medium x.control pχ env.continuous
    let q := Grey.source x.control χ 0
    let D := p.U u ∩ axisTube (ρ/2) Λ
    10^20 * Fusion.keV *
      (m.assistedEnergy x D q t + volume.real D * (50 - x.thermal 0)) =
    10^20 * Fusion.keV * (volume.real D * (50 + Rel.Q*x.s.burn t)) +
      (Booster.aux env pχ x.control p.U u).total t ∧
    Tendsto (fun h => (∫ n, m.crossing D 0 0 t h n ∂isotropic)/h) (𝓝[≠] 0)
      (𝓝 (m.outward D 0 0 t)) := by
  intro m q D
  have md : MeasurableSet D :=
    (p.labels.cuts.reg u hu).op.measurableSet.inter env.cone.inner.op.measurableSet
  have bd : Bornology.IsBounded D := (Booster.bounded env.cone.inner).subset inter_subset_right
  refine ⟨?_,m.outward_limit md bd 0 0 t⟩
  have g := regime x.control pχ env.continuous env.lower
  rw [m.boost_volume x g md bd ht,mul_add,Booster.aux,Booster.total _ _ _ _ ht.1]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
