/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainPerformance
public import PlasmaLean.Design.CircularMovingGraphBurnJoint

/-! # Autonomous comparison in the actual volumes of the balanced winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Fields MeasureTheory Axis PhaseData Forms Contract Burn.Operating
open CoilControl CoilControl.SmoothBoundary

namespace Bath.Burn.Retain.Layer

variable {T q : ℝ} {hT : T ∈ Icc 15 15.01} (a : Layer T hT q)

/-- Pressure in pascals, using both thermal and fast inventories. -/
def pascal (n t : ℝ) : ℝ := n*Fusion.keV*(2/3*((a.x t).thermal + (a.x t).WF))

theorem pascal_eq (n t : ℝ) : a.pascal n t = n*Fusion.keV*30 := by
  rw [pascal,Stock.energy]
  ring

theorem temperature_zero (i : PulseSpecies) : a.temp i 0 = 15 := by
  cases i
  · simp [temp,a.cell.depletion.init₁,a.cell.launch.mean]
    norm_num
  · simp [temp,a.cell.depletion.init₂,a.cell.launch.mean]
    norm_num
  · norm_num [temp,a.cell.initial.2.2.2.2.2]

end Bath.Burn.Retain.Layer

namespace GraphMetric

open Bath.Burn
variable {T : ℝ} {hT : T ∈ Icc 15 15.01}

/-- The same two pressure measurements, now with all helium retained. -/
def Retained (μ : ℝ) (a : Retain.Layer T hT 0.01) (b : Retain.Layer T hT 0.009) :
    CoilRequirement :=
  fun v H =>
    (∀ t ∈ Retain.I, ∀ r : AnglePoint,
      (‖v.G (torusMap v.R v.z r)‖^2 - ‖v.F (torusMap v.R v.z r)‖^2 =
        2*μ*(a.pascal (10^20) t - b.pascal (9*10^19) t)) ∧
      (‖H (torusMap v.S v.w r) + v.correction.Y (torusMap v.S v.w r)‖^2 -
        ‖v.G (torusMap v.S v.w r)‖^2 = 2*μ*b.pascal (9*10^19) t)) ∧
    (∀ t ∈ Retain.I, v.pressure (a.pascal (10^20) t) (b.pascal (9*10^19) t) =
      v.pressure 480652.9902 432587.69118) ∧
    ∃ g : Geometry, g.Matches (core v.R v.z) (core v.S v.w) ∧
      (∫ x, v.pressure 480652.9902 432587.69118 x) = 30 * Fusion.keV * g.count 1 ∧
      ∀ plant : Plant, plant.Safe →
        FinitePulsePerformance (Retain.target g) (Retain.history g plant a b)

theorem AtPressure.retained {μ : ℝ} (a : Retain.Layer T hT 0.01) (b : Retain.Layer T hT 0.009)
    {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    (v : TraceVacuum l j A B D E) (H : Space → Space)
    (h : AtPressure μ 480652.9902 432587.69118 v H) : Retained μ a b v H := by
  obtain ⟨_,_,_,_,perf⟩ := homogeneous_performance
  obtain ⟨jumps,pressure,g,matchG,e,_⟩ := h.measured perf v H
  refine ⟨?_,?_,g,matchG,e,fun p => Retain.performance g p a b⟩
  · intro t ht r
    simpa only [Layer.pascal_eq,Retain.Layer.pascal_eq] using jumps t ht r
  · intro t ht
    simpa only [Layer.pascal_eq,Retain.Layer.pascal_eq] using pressure t ht


open Bosch Filter Burn

/-- One pair of homogeneous cells and a winding family satisfying both
the prescribed open requirement and the retained-helium performance test. -/
def WithRetention (μ τ : ℝ) (req : CoilRequirement) : Prop :=
    ∃ T, ∃ hT : T ∈ Icc (15:ℝ) 15.01,
      ∃ a : Retain.Layer T hT 0.01, ∃ b : Retain.Layer T hT 0.009,
      ∃ i ∈ Ioo (0:ℝ) 1, ∃ j ∈ Ioo (0:ℝ) 1, ∃ r ∈ Ioo (0:ℝ) 1,
        let E := energyAt electron
        let M := Plasma.density electron i
        let H := Plasma.density electron j
        let C := Plasma.density electron r
        Electron.Profile volume E M 22.5 ∧ Electron.Profile volume E H 40 ∧
        Electron.Profile volume E C 10 ∧
        (∃ w g, Retain.Realizes volume E M H C a.x w g) ∧
        (∃ w g, Retain.Realizes volume E M H C b.x w g) ∧
        (∀ s, a.temp s 0 = 15 ∧ b.temp s 0 = 15) ∧
        WeakCoilFamily μ 480652.9902 432587.69118 τ
          (fun v H => req v H ∧ Retained μ a b v H)

theorem coil_retained_select (μ τ : ℝ) (hp : 0 < μ) (pt : 0 < τ)
    {C : CurvedFace → CurvedFace → ℝ → Prop} (hc : ByNarrowing C)
    {req : CoilRequirement} (hd : ByTracing μ 480652.9902 432587.69118 C req) :
    WithRetention μ τ req := by
  obtain ⟨θ,hθ,a,b,i,pi,j,pj,r,pr,m,h,c,g,k,_⟩ := Retain.homogeneous_retained
  exact ⟨θ,hθ,a,b,i,pi,j,pj,r,pr,m,h,c,g,k,fun s => ⟨a.temperature_zero s,b.temperature_zero s⟩,
    coil_weak_select μ _ _ τ hp (by norm_num) (by norm_num) pt hc
      (hd.and_pressure (extra := Retained μ a b) (AtPressure.retained a b))⟩

/-- Unconditional winding selection. The operating test remains conditional
on the separately supplied material limits in Retained. -/
theorem coil_retained (μ τ : ℝ) (hp : 0 < μ) (pt : 0 < τ) :
    WithRetention μ τ (AtPressure μ 480652.9902 432587.69118) := by
  apply coil_retained_select μ τ hp pt ByNarrowing.trivial
  intro i o l U V D K _ _ _ _ _
  refine ⟨univ,fun _ _ _ _ _ _ _ _ => univ_mem,?_⟩
  intro j x y A B G F v H _ _ _ p
  exact p

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
