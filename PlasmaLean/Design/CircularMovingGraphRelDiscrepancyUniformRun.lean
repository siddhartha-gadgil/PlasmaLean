/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformDuring
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFieldRun

/-! # Actual translated stopped runs supply the observed law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse.Discrepancy Pulse.Transport
open Average (Spacetime)
variable {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

variable (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))


open Rel.Kernel.Local.Reaction
theorem StoppedRun.observed_prefix (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (pl : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n)
    {S C t : ℝ} {center : ℕ → Space} {z ι : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    (w : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C center s P F z g)
    (mono : StrictMono ι) (short : t ∈ Ico 0 S) :
    ∃ D : ℝ, ∀ X : Set Space, ∀ᶠ n in atTop,
      Uniform.Observed (charges e) masses masses_pos h D t (P.loss+shift P) P.A N X
        (fun j => aligned (fun l => (r l).time) F center z j (ι n)) := by
  obtain ⟨B,_,u⟩ := StoppedRun.field_ceiling r b wall pt pl sg large unit pd
  refine ⟨(‖Pulse.Transport.electric‖+‖Pulse.Transport.magnetic‖)*B,fun X => ?_⟩
  filter_upwards [(w.mono.comp mono).tendsto_atTop.eventually (u.and (w.reach t short.2))]
    with n hn
  exact Uniform.observed_during (Y:=fun j => F j (z (ι n)))
    (r (z (ι n))).pulse (pd _) short.1 hn.2 (center _) hn.1 (fun j => w.represents j _)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
