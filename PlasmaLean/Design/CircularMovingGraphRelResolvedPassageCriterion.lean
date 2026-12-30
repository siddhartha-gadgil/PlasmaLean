/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageObservation
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidOrdinary
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticSurface

/-! # A lower estimate on the visitor count before choosing the rates -/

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

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}

theorem Patch.only (r₀ : Patch k U) :
    ∀ᶠ Λ : ℝ in atTop,
      Only (r₀.m.localize k.h) (tsupport r₀.η) U (SI.light*Λ) := by
  obtain ⟨r,p,h⟩ := r₀.near
  have u : Tendsto (fun Λ : ℝ => SI.light * Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have e := (tendsto_const_nhds (x:=SI.light * 10)).div_atTop u
  filter_upwards [e.eventually (gt_mem_nhds p)] with Λ j x b
  exact h x (cthickening_mono (le_of_lt j) _ b)

/-- The detector needs a geometric buffer, a protected patch and a
positive velocity moment. All constants precede the angular strengths. -/
def Adequate (r₀ : Patch k U) (v : Device τ β) (x : Zone v.a c 1)
    (ε : ℝ) (W : Set Space) (i : Fin 4) (H : ℝ) :=
    ∀ {w Λ L F M : ℝ} {A D : Set Space}
      {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
      {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F}
      {b : Family J x (Spatial.chargeUnit ε) M 10} {α : Fin 6 → ℝ}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {C K : ℝ} {P : Measure Book},
      Measured r y K C → ObservationDomain v W w Λ A D →
      expand Λ k.Ω ⊆ shieldInner v W w Λ → Process D r.system i P →
      1 ≤ SI.light*Λ → 0 ≤ α i.castSucc.castSucc →
      Only (r₀.m.localize k.h) (tsupport r₀.η) U (SI.light*Λ) →
      H / Rapid.reduction (α i.castSucc.castSucc) * (SI.light*Λ)^2 ≤
        P.real (reaching U (SI.light*Λ))

theorem Patch.adequate (r₀ : Patch k U) (ck : Smooth k) (f : Geometry k v ε U)
    (x : Zone v.a c 1) (W : Set Space) (i : Fin 4) (p : 0 < E)
    (law : ∀ {w Λ L F M : ℝ} {A D : Set Space}
      {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
      {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F}
      {b : Family J x (Spatial.chargeUnit ε) M 10} {α : Fin 6 → ℝ}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d},
      d.Preserved y r.cells → ObservationDomain v W w Λ A D →
      expand Λ k.Ω ⊆ shieldInner v W w Λ →
      ∀ t : ℝ, 1 ≤ t → ∀ {ψ κ N}, Stairs ψ κ N → ∀ᶠ m in atTop,
      Integrable (displayed r₀ i (SI.light*Λ) t (ψ m)) (occupied D r.system i 0 10) →
        E/Real.sqrt t * (SI.light*Λ)^2 ≤ ∫ s, displayed r₀ i (SI.light*Λ) t (ψ m) s
          ∂occupied D r.system i 0 10) :
    ∃ H > (0:ℝ), Adequate r₀ v x ε W i H := by
  obtain ⟨G,q,kG⟩ := r₀.bounded ck f x i
  refine ⟨E/(12*G),by positivity,?_⟩
  intro w Λ L F M A D S u J y hi b α d r C K P h obs o proc l z g
  obtain ⟨ψ,κ,N,s⟩ := stairs
  let t := max 1 (α i.castSucc.castSucc)
  have ht : 1 ≤ t := le_max_left _ _
  have j := r₀.criterion ck h.preserved obs o proc g (one_pos.trans_le ht)
    q.le (kG h obs o proc l z) s
    (law (r:=r) h.preserved obs o t ht s)
  rw [div_right_comm,div_mul_eq_mul_div,(div_le_iff₀ (by positivity : 0 < 12*G))]
  exact j.trans_eq (mul_comm _ _)

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
