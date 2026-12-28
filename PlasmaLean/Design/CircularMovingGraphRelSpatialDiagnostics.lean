/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAnchorFlux
public import PlasmaLean.Design.CircularMovingGraphRelSpatialObstruction
public import PlasmaLean.Design.CircularMovingGraphRelSpatialExteriorPeriodDevice

/-! # The exterior probes, moving layers and protected cuts of one device -/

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

open ExteriorPeriod

/-- The magnetic change within the pressure collars has strictly positive
volume on an open time interval before each T. -/
theorem Record.layer (rec : d.Record p o draw E₀ B₀ Z F r)
    (he : 0 < ε) {T : ℝ} (pt : 0 < T) (ten : T ≤ 10) :
    ∃ J : Set ℝ, IsOpen J ∧ J.Nonempty ∧ J ⊆ Ioo 0 T ∧ ∀ t ∈ J,
      0 < volume {z | Dilation.back (SI.light*Λ) z ∈ d.W ∧
        z ∈ collar d.v (SI.light*Λ) (SI.light*23) ∧ r.system.B t z ≠ r.system.B 0 z} := by
  have v := rec.protected_core
  obtain ⟨J,q,n,s,h⟩ := r.magnetic_change d.wall pulsePermeability_pos
    (by norm_num) he v.positive pt ten
  refine ⟨J,q,n,s,?_⟩
  intro t ht
  have jt := s ht
  by_contra! e
  apply h t ht
  have m : ∀ᵐ z : Space ∂volume,
      ¬(Dilation.back (SI.light*Λ) z ∈ d.W ∧ z ∈ collar d.v (SI.light*Λ) (SI.light*23) ∧
        r.system.B t z ≠ r.system.B 0 z) := by
    rw [ae_iff]
    simpa only [not_not] using nonpos_iff_eq_zero.mp e
  apply (ae_restrict_iff' (d.wall.wall.op.preimage
    (show Continuous (Dilation.back (SI.light*Λ)) by unfold Dilation.back; fun_prop)).measurableSet).mpr
  filter_upwards [m] with z hz i
  by_cases b : z ∈ collar d.v (SI.light*Λ) (SI.light*23)
  · exact not_ne_iff.mp (fun w => hz ⟨i,b,w⟩)
  have ht' : t ∈ Icc (0:ℝ) 10 := ⟨jt.1.le,jt.2.le.trans ten⟩
  exact (v.undisturbed.2 t ht' z b).2.trans
    (v.undisturbed.2 0 (by norm_num) z b).2.symm

/-- One band of exterior probes selected before the kinetic parameters.
The record at each realization admits `Record.exterior`, `Record.layer`
and `Record.marked_flow` simultaneously. -/
theorem diagnostics (d : Device τ b) :
    ∃ δ, Strip d.v d.W d.o d.Ψ δ ∧
    ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9,
    Homogeneous x ∧ Homogeneous y ∧ Reacting x y pulsePermeability d.v d.H ∧
    ∀ ε : ℝ, 0 < ε → LaunchJumps x y ε d.v d.H ∧
      d.Operating x y ε (fun Λ E U => d.markedCuts Λ E U ∧
        ExteriorPeriod.Clear d.v d.W d.o d.Ψ δ (SI.light*Λ)) := by
  obtain ⟨δ,s,_⟩ := d.exterior_family
  refine ⟨δ,s,?_⟩
  intro c hc
  obtain ⟨x,y,a,b,r,k⟩ := d.ten_seconds.2 c hc
  exact ⟨x,y,a,b,r,fun ε he => ⟨(k ε he).1,d.exterior_operating s (k ε he).2.1⟩⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
