/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSlabs

/-! # A sufficient field amplitude for all widths without a scattering lower bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle w.W C Λ tol}

open Spatial

open Stability.Peak MeteredRun Flights GraphMetric.Dilation
variable {κ : ℝ≥0} {ρ A : ℝ}



def stripPrice (κ : ℝ≥0) (ρ ε : ℝ) (P : Parameters) (N A : ℝ) :=
  max 1 (cap ε P N A * areaCost κ ρ)

theorem stripPrice_pos (κ : ℝ≥0) (ρ ε : ℝ) (P : Parameters) (N A : ℝ) :
    0 < stripPrice κ ρ ε P N A :=
  zero_lt_one.trans_le (le_max_left ..)

theorem physical_widths {width η γ : ℝ}
    (late : Late r.run M) (sg : Sample.Singular L angle) (he : 0 < ε)
    (sh : PolarShape κ ρ w.v w.H) (pr : 0 < ρ) (p : 1 ≤ Λ)
    (pη : 0 < η)
    (a : chargeThreshold ρ ε η (stripPrice κ ρ ε par N M) < w.l)
    {I : ℝ} (q : TimeControl r I) (read : Readings r width η γ) :
    AllReadings r width η γ := by
  have pl := zero_lt_one.trans_le p
  have b : ∀ u ∈ Ioc (0:ℝ) 1, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
      slabRate r z u t ≤ stripPrice κ ρ ε par N M * Λ := by
    intro u hu z hz t ht
    exact (physical_slab late sg he ht sh pr p hz hu).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) pl.le)
  refine ⟨read,q.peaks he pl sh.1 pr pη (stripPrice_pos ..) a zero_lt_one
    (A:=γ * |linkedSI w ε Λ|) (fun _ hz => (read.sharp _ hz).2.1) b,?_⟩
  intro u hu z hz t ht
  exact (mul_le_mul_of_nonneg_left (b u hu z hz t ht) (sq_nonneg _)).trans_lt
    (charge_bound sh.1 pr he pl pη a)

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
