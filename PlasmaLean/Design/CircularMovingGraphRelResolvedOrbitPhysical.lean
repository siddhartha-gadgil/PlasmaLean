/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitStrip
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasured

/-! # The aligned collar in the measured SI fields -/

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

/-- A reference field in tesla only has to agree on the intended collar. -/
def Identifies (k : Collar B) (v : Device τ β) (ε : ℝ) : Prop :=
  ∀ x ∈ k.Ω, B x = magneticUnit ε • v.v.field v.H x

theorem aligned (h : Measured r y K C) (e : Identifies k v ε)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ) :
    Aligned k r.system (SI.light*Λ) := by
  intro t a j
  have p : Spatial.back a ∈ shieldInner v W w Λ := o (by
    change Dilation.back Λ (Spatial.back a) ∈ k.Ω
    rw [CompleteRun.scale_back]
    exact j)
  obtain ⟨u,b⟩ := h.fields.fixed t a (Or.inr p.2)
  have m := (h.preserved.still 0 (by norm_num)).2 p.2
  rw [h.preserved.launch.2.1,Function.comp_apply,CompleteRun.scale_back] at m
  rw [b,m,e _ j]
  exact ⟨u,rfl⟩

theorem no_diffusion (r : Measurement d) (a : α i.castSucc.castSucc = 0) :
    ∀ p : Space, r.system.ν i ‖p‖ = 0 := by
  intro p
  simp only [r.rate_eq,a,zero_div]

theorem collisionless (g : Controlled D r.system i R) (a : α i.castSucc.castSucc = 0) :
    ∀ᵐ z ∂R, Free r.system i z :=
  free g (no_diffusion r a)

/-- Uniform in all times of contact, with the same SI fields, the
same particle histories and both ends of every active interval. -/
theorem contacts (h : Measured r y K C) (e : Identifies k v ε)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (g : Controlled D r.system i R) (a : α i.castSucc.castSucc = 0)
    (small : k.window (SI.light*Λ) i (r.system.u i).R < k.δ) :
    ∀ᵐ z ∂R, ∀ t ∈ Icc (z first).1 (z last).1,
      trace (SI.light*Λ) z t ∈ k.sheet →
      MapsTo (trace (SI.light*Λ) z) (Icc (z first).1 t)
        (k.strip (k.window (SI.light*Λ) i (r.system.u i).R)) := by
  filter_upwards [collisionless g a] with z hz
  intro t ht j
  exact hz.before (aligned h e o) (mul_pos light_pos d.length) (hz.cap k _) small j ht

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
