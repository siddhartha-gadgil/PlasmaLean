/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformRun

/-! # Uniform cone convergence against homogeneous inventory cells -/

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

theorem StoppedRun.flat_lateral (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (pl : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n)
    {S C τ : ℝ} {center : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    (w : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C center s P F z g)
    (short : τ ∈ Ico 0 S) (pos : 0 ≤ L)
    {X J : Set Space} (cp : IsCompact X) (mj : MeasurableSet J)
    (sub : ∀ x ∈ J, closedBall x τ ⊆ X)
    {Y : Pulse.Exterior.Profile} {Z : ℝ → Cell} (ref : ReferenceCell a s P τ L Y Z)
    (j : Fin 6)
    (bulk : Flat.Bulk τ L X (Flat.diff (fun n => (r n).time) F center z Y j))
    (η : ℝ) (pη : 0 < η) :
    ∀ᶠ n in atTop, ∀ᵐ y ∂volume.restrict (J ×ˢ Icc 0 τ),
      |Lateral.discrepancy (Uniform.cost L (Flat.diff (fun n => (r n).time) F center z Y j n)) y| ≤ η := by
  obtain ⟨_,v⟩ := StoppedRun.observed_prefix r b wall pt pl sg large unit pd w strictMono_id short
  obtain ⟨B,u⟩ := (ref.compact j).exists_bound_of_continuous (ref.smooth j).continuous
  let d := Uniform.translated 0
  have cd : Continuous d.axial := by unfold Column.Sheet.Coordinates.axial; fun_prop
  obtain ⟨R,bv⟩ := cp.exists_bound_of_continuousOn cd.continuousOn
  have hz : ∀ x ∈ J, |d.axial x| + τ ≤ R+τ :=
    fun x hx => add_le_add (bv x (sub x hx (mem_closedBall_self short.1))) le_rfl
  have hm : Measurable (fun y : Uniform.Domain => Y j (y.1.1,y.2)) :=
    (ref.smooth j).continuous.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact Uniform.aligned_trace d h sg w short.1 pos short.2.le cp mj sub hz hm
    (fun y => u (y.1.1,y.2)) (v X) j bulk η pη

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
