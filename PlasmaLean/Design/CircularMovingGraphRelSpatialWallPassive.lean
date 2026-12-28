/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallPlant

/-! # Realization of wall readings on the same measured history -/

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


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse PhaseData Spatial Cuts

variable {ε C : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

open PlasmaLean.Contract

/-- The measured pulse has emitters and a receiving surface, but there is
no path to it during the test. Every passive network on the patches admits
a solution and every solution gives exactly the recorded peak readings.
The only external heat input is a causal load from the released pulse. -/
def MeteredRun.Passive (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (draw : ℝ≥0) (h : PulseHistory 10) : Prop :=
  (∃ t ∈ Ioc (0:ℝ) 10, (r.origins t).Nonempty) ∧
  (frontier (Dilation.back (SI.light*Λ) ⁻¹' W)).Nonempty ∧
  (∀ t ∈ Icc (0:ℝ) 10, ¬ r.arrival t) ∧
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (n : WallNetwork ι) (q : ι → ℝ → ℝ),
    r.CausalLoad q →
      (∃ T, n.Dynamics q T) ∧
      ∀ T, n.Dynamics q T →
        (∀ i t, t ∈ Icc (0:ℝ) 10 → T i t = 300 ∧ q i t = 0) ∧
        (WallNetwork.plant q T draw).Safe ∧
        Operation.PlantReadings (WallNetwork.plant q T draw) h

/-- Receiver positions and causal responses are chosen after the observation.
Neither changes the measured history in the isolated model. -/
theorem PulsePlan.Readings.passive {B : Set Space} {lo hi : ℝ}
    {p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ}
    {h : PulseHistory 10} {draw : ℝ≥0} (k : p.Readings r h)
    (m : Operation.PlantReadings (WallNetwork.uniform draw) h)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pl : 0 < Λ) (sep : WallSeparated v W Λ) :
    r.Passive draw h := by
  refine ⟨k.active,wall.receiver pl,fun _ ht => r.no_arrival wall pl sep ht,?_⟩
  intro ι _ _ n q hq
  have b := hq.zero wall pl sep
  refine ⟨⟨_,n.equilibrium b⟩,fun T d => ⟨fun i t ht => ⟨d.unloaded b i t ht,b i t ht⟩,
    d.safe b draw,?_⟩⟩
  rwa [d.readout b]

/-- External heating requires a different model. A single nonzero
incident heat measurement during the test contradicts this causal model. -/
theorem MeteredRun.Passive.reject {draw : ℝ≥0} {h : PulseHistory 10}
    (k : r.Passive draw h) {ι : Type} {q : ι → ℝ → ℝ} {i : ι}
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) (load : q i t ≠ 0) : ¬ r.CausalLoad q :=
  fun e => k.2.2.1 t ht (e i t ht load)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
