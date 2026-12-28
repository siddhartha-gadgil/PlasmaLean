/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryGauss
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMeasure

/-! # All-time electric measurements on a complete physical pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


open Pulse.Spatial
variable {s : Sensors} {ε Λ D G K₀ : ℝ} {u : ℝ → Space → Cell}

/-- Charge from all five charged populations, including fast helium,
measured by the total electric field on every cut. -/
theorem CompleteRun.system_gauss
    (w : CompleteRun v H x y (chargeUnit ε) 10 (by norm_num) P P₀ R N Q L s rate Λ tol)
    (p : Every.Traces a.p P masses (charges (chargeUnit ε)) rate 10 L (Λ*R+10) (P.A+10*N)
      w.g (w.run 0).w (w.run 0).u₀ (H ∘ Dilation.back Λ) w.J u)
    (pm : 0 ≤ P.A+10*N) (sg : Sample.Singular L rate)
    (he : 0 < ε) (o : Observed W (w.run 0).u₀ (H ∘ Dilation.back Λ) w.J K₀)
    (ho : o.Every) (f : Profiles a.p P u (P.A+10*N) G D)
    (pd : 0 < D) (sd : Sample.Singular D rate) :
    Cuts.Gauss W 10 ε (Operation.input (system o f pd sd p) a.p P u).state.charge
      (system o f pd sd p).E :=
  Every.si_gauss w.whole p (w.run 0).prepared pm w.meas sg he (thermal o f pd sd p)
    o ho (system_E o f pd sd p)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
