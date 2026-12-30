/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceCapSurface

/-! # The total censored duration on an actually visiting path -/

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

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

variable {U : Set Space}

theorem alive_in_pulse (p : Kinetic.Process D Y i P) :
    ∀ᵐ z ∂P, live z ⊆ I := by
  filter_upwards [p.histories] with z h
  obtain ⟨_,a,_,_,_,u,_⟩ := h
  have b : (z first).1 ∈ I := by rw [← a first]; exact (u _ first.property).1
  have e : (z last).1 ∈ I := by rw [← a last]; exact (u _ last.property).1
  exact Icc_subset_Icc b.1 e.2

theorem Good.reached (h : Good A i z) (e : Edge A U ℓ) (q : live z ⊆ I) :
    (allTimes A z).Nonempty ↔ z ∈ reaching U ℓ := by
  constructor
  · rintro ⟨t,r⟩
    have a := h.mem_all.mp r
    exact ⟨t,Ioo_subset_Icc_self (h.interior _ a).2,(e _).mp a.2⟩
  rintro ⟨t,m,f⟩
  exact ⟨t,h.mem_all.mpr ⟨q m,(e _).mpr f⟩⟩

theorem Good.cap (h : Good A i z) (e : Edge A U ℓ) (q : live z ⊆ I) :
    cost A 10 z ∈ Icc ((reaching U ℓ).indicator (fun _ => (10:ℝ)) z)
      ((reaching U ℓ).indicator (fun _ => (20:ℝ)) z) := by
  by_cases m : z ∈ reaching U ℓ
  · rw [indicator_of_mem m,indicator_of_mem m]
    exact Capped.interval ((h.reached e q).mpr m) (fun _ k => (h.mem_all.mp k).1)
  have f := Finset.not_nonempty_iff_eq_empty.mp (mt (h.reached e q).mp m)
  simp [cost,Capped.total,f,m]

theorem ClockData.integral (h : ClockData P A i) (g : Kinetic.Process D Y i P)
    (e : Edge A U ℓ) (v : NullMeasurableSet (reaching U ℓ) P) :
    (∫ z, Encounter.cost A 10 z ∂P) ∈ Icc (10 * P.real (reaching U ℓ)) (20 * P.real (reaching U ℓ)) := by
  have := g.finite
  have p := h.cost (by norm_num : 0 < (10:ℝ))
  have a := integral_mono_ae ((integrable_const (10:ℝ)).indicator₀ v) p
    ((h.good.and (alive_in_pulse g)).mono fun _ b => (b.1.cap e b.2).1)
  have b := integral_mono_ae p ((integrable_const (20:ℝ)).indicator₀ v)
    ((h.good.and (alive_in_pulse g)).mono fun _ b => (b.1.cap e b.2).2)
  rw [integral_indicator₀ v,setIntegral_const,smul_eq_mul,mul_comm] at a b
  exact ⟨a,b⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
