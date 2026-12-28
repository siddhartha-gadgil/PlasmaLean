/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityThermal

/-! # Pointwise lower estimates including the exterior collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}

open SI.System

/-- A deficit measured against the extrapolated design, including the
empty collar of the extrapolated shell. -/
structure Floor (q : Survey v W B d D Λ)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (u : ℝ → Space → Cell) (t C α β : ℝ) (f : Space → ℝ) : Prop where
  int : IntegrableOn f q.E
  lower : ∀ᵐ z ∂volume.restrict q.E,
    nominal (scaledInner v (SI.light*Λ)) α β z - C*gap v Λ x y u t z ≤ f z

theorem number_floor (th : Spatial.Thermal σ a.p P u) (ht : t ∈ Retain.I)
    (q : Survey v W B d D Λ) (j : PulseSpecies) :
    Floor q x y u t (10^20) (x.number j t) (y.number j t) ((σ.u (position j)).number t) := by
  classical
  refine ⟨IntegrableOn.of_bound q.tested.cuts.reg_E.bd.measure_lt_top
    (σ.count_meas _ t).aestronglyMeasurable σ.maxCount (ae_of_all _ (σ.count_limit _ t)),?_⟩
  filter_upwards with z
  obtain ⟨i,o,e⟩ := gap_values (x:=x) (y:=y) (u:=u) (v:=v) (t:=t) (Λ:=Λ) z
  unfold nominal
  by_cases a : z ∈ scaledInner v (SI.light*Λ)
  · rw [piecewise_eq_of_mem _ _ _ a,i a]
    linarith only [(abs_le.mp (number_error th ht x j z)).1]
  rw [piecewise_eq_of_notMem _ _ _ a]
  by_cases b : z ∈ scaledOuter v (SI.light*Λ)
  · rw [o a b]
    linarith only [(abs_le.mp (number_error th ht y j z)).1]
  rw [e b,SI.phase_number]
  refine le_trans ?_ measureReal_nonneg
  linarith only [le_trans (le_abs_self _) ((zone_bound y ht).1 j)]

theorem heat_floor (th : Spatial.Thermal σ a.p P u) (ht : t ∈ Retain.I)
    (q : Survey v W B d D Λ) (p : SI.Powers) :
    Floor q x y u t heatCost (Fusion.keV*x.measured t) (Fusion.keV*y.measured t)
      (energyDensity σ p q.k t) := by
  classical
  refine ⟨density_int σ p q.grid q.meas q.tested.cuts.reg_E ht,?_⟩
  filter_upwards [q.grid.cover] with z h
  obtain ⟨j,m,l⟩ := h
  obtain ⟨i,o,e⟩ := gap_values (x:=x) (y:=y) (u:=u) (v:=v) (t:=t) (Λ:=Λ) z
  unfold nominal
  by_cases a : z ∈ scaledInner v (SI.light*Λ)
  · rw [piecewise_eq_of_mem _ _ _ a,i a]
    simpa only [mul_one] using center_sum (p:=p) th q.grid q.meas ht x m l
  rw [piecewise_eq_of_notMem _ _ _ a]
  by_cases b : z ∈ scaledOuter v (SI.light*Λ)
  · rw [o a b,show (9:ℝ)*10^19 = 10^20*0.9 by norm_num]
    exact center_sum th q.grid q.meas ht y m l
  rw [e b,mul_one]
  refine le_trans ?_ (center_nonneg th m l)
  have k : (10:ℝ)^20 ≤ heatCost := le_max_left ..
  linarith only [k,le_trans (le_abs_self _) (zone_bound y ht).2.1]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
