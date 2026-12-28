/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceProjection
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpPeak

/-! # Canonical continuous section current in amperes -/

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
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

open Transit.Heat Transit.Heat.Signed
variable {α : Fin 6 → ℝ} {δ : ℝ}

/-- Current at a specified SI offset and time, recovered by narrowing
the physical detector while holding the time fixed. -/
def instantCurrent (r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (z t : ℝ) := limUnder (𝓝[>] (0:ℝ)) (Offset.mean (amperes r t) z)

/-- The transverse mean has a limit at every positive time and every
offset. At each such time this continuous function represents the actual
kinetic coarea density almost everywhere in the offset. -/
structure ContinuousSections
    (r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol) : Prop where
  joint : ContinuousOn (fun q : ℝ × ℝ => instantCurrent r q.2 q.1) (Ioc (0:ℝ) 10 ×ˢ univ)
  limit : ∀ t ∈ Ioc (0:ℝ) 10, ∀ z : ℝ,
    Tendsto (Offset.mean (amperes r t) z) (𝓝[>] 0) (𝓝 (instantCurrent r z t))
  agrees : ∀ t ∈ Ioc (0:ℝ) 10, ∀ᵐ z, instantCurrent r z t = amperes r t z

theorem continuous_of_data (v : FlowData r.cells α)
    (he : 0 < ε) (pl : 0 < Λ) (pα : ∀ i, 0 < α i) : ContinuousSections r := by
  have j (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 10) :=
    amperes_integrable r he pl (Ioc_subset_Icc_self ht)
  have u (δ : ℝ) (p : 0 < δ) : Approximable (window δ) (smoothRead (amperes r)) :=
    rescale light_pos (physical v he pl pα p)
  refine ⟨sharp_continuous j u,?_,fun t ht => sharp_ae (j t ht) (u _ ht.1) ht.2⟩
  intro t ht z
  have h := trace_limit (j t ht) (u _ ht.1) ht.2 z
  rw [instantCurrent,h.limUnder_eq]
  exact h

theorem ContinuousSections.time (h : ContinuousSections r) (z : ℝ) :
    ContinuousOn (instantCurrent r z) (Ioc (0:ℝ) 10) := by
  have k := h.joint.comp (show ContinuousOn (fun t : ℝ => (t,z)) (Ioc (0:ℝ) 10) by fun_prop)
    (fun _ ht => ⟨ht,mem_univ _⟩)
  simp only [Function.comp_def] at k
  exact k

theorem ContinuousSections.offset (h : ContinuousSections r) (ht : t ∈ Ioc (0:ℝ) 10) :
    Continuous (fun z => instantCurrent r z t) := by
  have k := h.joint.comp_continuous (show Continuous (fun z : ℝ => (t,z)) by fun_prop)
    (fun _ => ⟨ht,mem_univ _⟩)
  simp only [Function.comp_def] at k
  exact k


end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
