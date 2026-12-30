/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticSupport

/-! # Momentum control at the entry times, including zero lifetimes -/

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

namespace Magnetic

variable {m : Mask k} {ℓ ρ : ℝ}


theorem creation_cap (h : d.Preserved y r.cells)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ) (u : Support b i P) :
    ∀ᵐ s ∂created D r.system i, s ∈ zoneCap k (SI.light*Λ) P := by
  let Z := zoneCap k (SI.light*Λ) P
  have z : MeasurableSet Zᶜ := (closed_zone k _ _).measurableSet.compl
  apply ae_iff.mpr
  change created D r.system i Zᶜ = 0
  rw [created_apply _ _ _ z]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have tI : t ∈ I := Ioc_subset_Icc_self ht
  have l := (ae_restrict_iff' protectedSI_open.measurableSet).mp (slice_eq h tI i)
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_of_ae (s:=D) l] with x j
  by_cases e : (SI.light*Λ)⁻¹ • x ∈ k.Ω
  · rw [j (inside_zone o e)]
    exact measure_mono_null (fun p a => show ¬ ‖p‖ ≤ P from fun f => a (fun _ => f))
      (ae_iff.mp (u.source t tI))
  exact measure_mono_null
    (show (fun p : Space => (t,x,p)) ⁻¹' Zᶜ ⊆ ∅ from
      fun p a => False.elim (a (fun j => False.elim (e j)))) (measure_empty)

theorem incoming_cap (h : d.Preserved y r.cells)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ) (u : Support b i P) :
    ∀ᵐ s ∂incoming D r.system i 0 10, s ∈ zoneCap k (SI.light*Λ) P :=
  ae_add_measure_iff.mpr
    ⟨sample_cap h o u.phase (by norm_num [I]),creation_cap h o u⟩

theorem path_cap (h : d.Preserved y r.cells)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ) (u : Support b i P)
    (g : Gross.Tree.Kinetic.Process D r.system i R) :
    ∀ᵐ z ∂R, Cap k (SI.light*Λ) z P := by
  have a := incoming_cap (D:=D) h o u
  rw [Gross.Tree.Kinetic.incoming,← g.entries] at a
  have j := (ae_map_iff (measurable_pi_apply first).aemeasurable
    (closed_zone k _ _).measurableSet).mp a
  filter_upwards [g.histories,positive_life h o u.phase g,j] with z f l t
  rcases f.2.2.1.eq_or_lt with e|e
  · intro s hs
    have v : s = (z first).1 := (hs.2.trans e.ge).antisymm hs.1
    have b : (z first).1 ∈ I := by
      rw [← f.2.1]
      exact (f.2.2.2.2.2.1 _ first.property).1
    have c := f.2.2.2.1 _ (show s ∈ Icc 0 (z first).1 by rw [v]; exact ⟨b.1,le_rfl⟩)
    change travel z s ∈ zoneCap k (SI.light*Λ) P
    rw [c]
    exact t
  exact l e

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
