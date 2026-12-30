/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipSign
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBinTarget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassOdd

/-! # Invariance of held positions against smooth tests inside protected plasma -/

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


open Resolved.Maximal
variable {r : Measurement d} {A₀ D₀ U : Set Space} {G : ℝ → Phase → ℝ}
  {a₀ b₀ : I} {s δ η C : ℝ} {χ h : Space → ℝ} {u₀ : Jet Phase}

theorem smooth_zero (h : d.Preserved y r.cells) (reg : Cuts.Regular D)
    (q : tsupport χ ⊆ protectedSI v W w Λ) (i : Fin 4) (a b : I) :
    (∫ s in Bin.slice a b, (scalar i χ).2.1 s ∂Kinetic.occupied D r.system i 0 10) = 0 := by
  rw [← integral_indicator (Bin.slice_meas a b)]
  apply integral_odd r h reg i
  rintro ⟨t,x,p⟩
  by_cases k : x ∈ protectedSI v W w Λ
  · by_cases j : (a:ℝ) ≤ t ∧ t ≤ b
    · simp [Bin.slice,reflect,k,scalar,speed_reflect,indicator,j]
    simp [Bin.slice,reflect,k,indicator,j]
  have x₀ := fderiv_of_notMem_tsupport ℝ (mt (@q x) k)
  simp [reflect,k,scalar,x₀,indicator]

theorem smooth_balance (h : d.Preserved y r.cells) (reg : Cuts.Regular D)
    (p : Process D r.system i P) (ab : a₀ ≤ b₀)
    (c : ContDiff ℝ ∞ χ) (q : tsupport χ ⊆ protectedSI v W w Λ) :
    (∫ z, χ (particlePosition z b₀) - χ (particlePosition z a₀) ∂P) = 0 := by
  have m := scalar_mem r.system i c
  obtain ⟨_,j,u⟩ := regularity reg m
  have a := Bin.delta_int (a:=a₀) (b:=b₀) p m
  obtain ⟨b,g⟩ := Bin.mean reg p a₀ b₀ j u
  have w := Bin.delta_mean p m ab (A:=univ) MeasurableSet.univ
  rw [setIntegral_univ] at w
  have e := integral_add a b
  rw [w,g,smooth_zero h reg q,zero_add] at e
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards [Bin.delta_eq reg p m ab] with z k
  rw [k]
  simp only [particlePosition,scalar]
  ring

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
