/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxPhysicalSource

/-! # The physical cumulative outward matter transfer on an observed volume -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {τ β c ε : ℝ} {d : Device τ β}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)
open Gross.Tree.Kinetic.Joint

/-- Full momentum space, particle units (per m³), physical time and
physical volume. D denotes a cut in nominal laboratory coordinates. -/
def outflow (k : ℝ) (D : Set Space) (i : Fin 6) (w : Space → ℝ) :=
  let f := ReactionLaw.distribution k r.cells
  let A := pull k k⁻¹ (slotForce r.system i)
  exported (region k D) (amountAt f i w)
    (sourceAt k d.a.p P f i A (α i / k) w)

variable {k : ℝ} {i : Fin 6} {u : Cuts.Capped W}

theorem outflow_eq (h : Daughter u d.a.p P r.cells i (slotForce r.system i) (α i))
    (q : 0 < k) (m : MeasurableSet D) (w : Space → ℝ) (t : ℝ) :
    outflow r k D i w t = k^2 * release D u w (t/k) := by
  dsimp only [outflow]
  rw [amount_at h,source_at h q,exported,amount q m,amount q m]
  simp_rw [Dilute.power q m]
  rw [Dilute.timed q,zero_div,release,exported,mul_add,mul_sub]

theorem right_scale {F G : ℝ → ℝ} {b : ℝ} (q : 0 < k)
    (e : ∀ t, G t = k^2 * F (t/k)) (h : HasDerivWithinAt F b (Ici 0) 0) :
    HasDerivWithinAt G (k*b) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left] at h ⊢
  have y : Tendsto (fun t : ℝ => t/k) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have j : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_div] using j.div_const k
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_pos ht q
  refine ((h.comp y).const_mul k).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have a : 0 < t := ht
  rw [Function.comp_apply,slope_def_field,slope_def_field,e,e,zero_div,sub_zero,sub_zero]
  field_simp

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
