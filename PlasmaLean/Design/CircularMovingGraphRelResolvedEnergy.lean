/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedDynamics

/-! # Passing the exact energy balance on the same subsequence -/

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
variable {τ β c e T P₀ R N Q L F S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {hi : Rel.Collision.A+7000 ≤ F} {rate : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (rate i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ w : ℝ} {pw : 0 < w} {pΛ : 0 < Λ} {f₀ : Total}

open PlanarCap

theorem Run.global_energy_solution
    (m : MemLp (v.H ∘ Dilation.back Λ) 2 volume)
    (cH : Measurable (v.H ∘ Dilation.back Λ))
    (thin : Tendsto ε atTop (𝓝 0))
    (b : LaunchCap.Bounds v.v v.H C₀)
    (r : ∀ n, Run v pw pΛ e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) f₀ (k n) h (δ n))
    (unit : ∀ n, (k n).UnitAt (ε n)) (ph : ∀ n, ε n ≤ 1)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) (pl : 0 < L) (ps : 0 < S)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ (r n).time)
    (sing : Sample.Singular L rate) (lim : Tendsto δ atTop (𝓝 0)) :
    ∃ Y z g J, Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L
        (stopBudget P T N) (fun _ => 0) (Sensors.radial _ d F hi) P Y z g ∧
      GlobalDynamics (Sensors.radial _ d F hi) v.a.p P masses (charges e) rate S L (Λ*R+S) g
        f₀ (field v pw pΛ) (v.H ∘ Dilation.back Λ) J ∧
      GlobalEnergy (Sensors.radial _ d F hi) v.a.p P S L g f₀ (field v pw pΛ) J := by
  obtain ⟨Y,z,g,J,w,j⟩ := Run.global_solution m cH thin b r unit ph ct pr pd pl ps reach sing lim
  refine ⟨Y,z,g,J,w,j,?_⟩
  have bd (n) : P.A+(r n).time*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (r n).le (r n).source.safe.growth) _
  exact w.global_energy (src := fun n => (r n).source.prefix (r n).le)
    (M := fun _ => P.A) (N := fun _ => N) (Q := fun _ => Q) (R := Λ * R)
    (δ := δ) (p := fun n => (r n).pos.le) (D := fun n => (r n).D)
    (x := fun _ => f₀) (Y := fun _ => field v pw pΛ)
    (u := fun n => prefixHistory (r n).le (r n).u)
    (fun n => (r n).pulse) j.timeInt j.current bd unit thin
    (fun _ => ⟨rfl,rfl⟩)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
