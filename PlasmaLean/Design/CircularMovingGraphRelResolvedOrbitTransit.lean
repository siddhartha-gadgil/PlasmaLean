/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitAllContacts

/-! # Choose the flight horizon in units of a transit time -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

variable {V Δ : ℝ} {H : Set Space}
open Gross.Tree.Kinetic.Joint

variable {σ ℓ : ℝ}

def Collar.arm (k : Collar B) (i : Fin 4) (P σ : ℝ) :=
  P / |Collar.coupling i| * (2*k.A + k.C*σ) * Real.exp (k.G*σ)

theorem Collar.arm_nonneg (k : Collar B) (i : Fin 4) (p : 0 ≤ P) (s : 0 < σ) :
    0 ≤ k.arm i P σ := by
  have a := k.nonnegA
  have c := k.nonnegC
  unfold arm
  positivity

theorem Collar.arm_eq (k : Collar B) (i : Fin 4) (P σ : ℝ)
    (l : 0 < ℓ) (q : 0 < V) :
    k.width ℓ (Collar.coupling i) P V (σ*ℓ/V) = k.arm i P σ / ℓ := by
  have h : V * (σ*ℓ/V) / ℓ = σ := by field_simp
  unfold width arm
  rw [h,← div_div]
  ring

theorem Geometry.linear (g : Geometry k v ε U) :
    ∃ M₀ > (0:ℝ), ∀ s ∈ Icc (0:ℝ) (1/2), volume.real (k.strip s) ≤ M₀*s := by
  obtain ⟨a,j,r⟩ := g.thin
  refine ⟨a,j,?_⟩
  intro s p
  rcases p.1.eq_or_lt with t|t
  · subst s
    have l : Tendsto (fun u : ℝ => a*u) (𝓝[>] 0) (𝓝 (a*0)) :=
      tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    apply ge_of_tendsto l
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with u h
    have b : k.strip 0 ⊆ k.strip u := fun _ m => ⟨m.1,m.2.trans h.1.le⟩
    have f : volume (k.strip u) ≠ ⊤ := measure_ne_top_of_subset
      (show k.strip u ⊆ closure k.Ω from fun _ i => i.1) g.compact.measure_lt_top.ne
    exact (measureReal_mono b f).trans (r u h)
  exact r s ⟨t,p.2⟩

def exposure (b : Family J x (Spatial.chargeUnit ε) M 10) (i : Fin 4) (V σ ℓ : ℝ) :=
  (entryDensity b i).toReal + (dwellDensity x i).toReal * V / (σ*ℓ)

theorem cost_eq (b : Family J x (Spatial.chargeUnit ε) M 10) (i : Fin 4)
    (V σ ℓ : ℝ) : cost b i (σ*ℓ/V) = exposure b i V σ ℓ := by
  unfold cost exposure
  rw [div_div_eq_mul_div]

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
