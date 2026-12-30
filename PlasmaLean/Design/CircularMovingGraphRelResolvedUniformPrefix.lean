/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedTrace
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformRadial
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformDeparture
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformBulk

/-! # Control on strict prefixes by a single field bound -/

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

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β c e T P₀ R N Q L S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {rate : ℕ → Fin 6 → ℝ → ℝ}
    {h : ∀ n i, Measurable (rate n i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ width : ℕ → ℝ} {pw : ∀ n, 0 < width n} {pΛ : ∀ n, 0 < Λ n} {f₀ : ℕ → Total}

open Pulse.Discrepancy.Exterior Pulse.Exterior Column
open Pulse.Discrepancy Pulse.Transport Pulse.Discrepancy.Comparison
open Average (Spacetime)
variable (r : ∀ n, Run v (pw n) (pΛ n) e T p P P₀ R N Q L
      s (f₀ n) (k n) (h n) (δ n))

open Pulse.Retarded

def Run.Bounded (B : ℝ) : Prop := ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (r n).time, ∀ y : Space,
      ‖((k n).observe (extend (r n).pos.le (prefixHistory (r n).le (r n).u) t) y,
        (r n).D.val t y)‖ ≤ B

theorem Run.drifting_prefix {B : ℝ} (bound : Run.Bounded r B) (pd : ∀ n, 0 < δ n)
    {S t : ℝ} {center : ℕ → Space} {z ι : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    (w : Pulse.Frames (fun n => (r n).time) (fun n => (r n).f) S L center s F z)
    (mono : StrictMono ι) (short : t ∈ Ico 0 S) :
    ∃ D : ℝ, ∀ X : Set Space, ∀ᶠ n in atTop,
      Uniform.Observed (charges e) masses masses_pos (h (z (ι n))) D t (P.loss+shift P) P.A N X
        (fun j => aligned (fun l => (r l).time) F center z j (ι n)) := by
  refine ⟨(‖Pulse.Transport.electric‖+‖Pulse.Transport.magnetic‖)*B,fun X => ?_⟩
  filter_upwards [(w.mono.comp mono).tendsto_atTop.eventually (bound.and (w.reach t short.2))]
    with n hn
  exact Uniform.observed_during (Y:=fun j => F j (z (ι n)))
    (r (z (ι n))).pulse (pd _) short.1 hn.2 (center _) hn.1 (fun j => w.represents j _)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
