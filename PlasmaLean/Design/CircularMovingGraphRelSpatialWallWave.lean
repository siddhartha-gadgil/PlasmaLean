/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalSynchronized

/-! # Finite propagation of the Maxwell field on the full released pulse -/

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

open Pulse PhaseData

/-- The Maxwell disturbance does not propagate beyond the light cone of
the occupied region, on every time slice including the endpoints. -/
theorem CompleteRun.exterior_wave
    (r : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pos : 0 < Λ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂volume, z ∉ cthickening t (Dilation.back Λ ⁻¹' closure (core v.S v.w)) →
      forced (r.run 0).u₀ (fun s => -r.J s) t z = (r.run 0).u₀ z := by
  let D := Dilation.back Λ ⁻¹' closure (core v.S v.w)
  have cp : IsCompact D := by
    let e := (Homeomorph.smulOfNeZero Λ pos.ne' : Space ≃ₜ Space)
    have z : D = e '' closure (core v.S v.w) := by
      rw [e.image_eq_preimage_symm]
      rfl
    rw [z]
    exact v.dom.co.image e.continuous
  have init n : ∀ᵐ y ∂ν, y.1 ∉ D → (r.run n).w y = 0 :=
    ((r.run n).nominal.2.1.and (r.run n).relative.vacant).mono fun _ a j =>
      a.2 (a.1.2.2 (fun u => j (subset_closure u)))
  obtain ⟨src,_⟩ := r.sample.global_current_support (src := fun n => (r.run n).source.prefix (r.run n).le)
    (M := fun _ => P.A) (N := fun _ => N) (P := fun _ => Q) (R₀ := Λ * R)
    (δ := r.ε) (p := fun n => (r.run n).pos.le) (D := fun n => (r.run n).D)
    (x := fun n => (r.run n).w) (Y := fun n => (r.run n).u₀)
    (u := fun n => prefixHistory (r.run n).le (r.run n).u)
    (fun n => (r.run n).pulse) r.law.current r.pos init
  apply WaveZone.exterior_frozen cp _ src r.law.timeInt.neg ht
  intro y l δ
  apply (r.run 0).nominal.2.2.2
  intro x hx bad
  apply disjoint_left.mp δ hx
  change Dilation.back Λ x ∈ closure (core v.S v.w)
  rcases bad with ⟨z,e⟩|⟨z,e⟩
  · apply closure_mono v.dom.nested
    rw [← e,← wall.first,← wall.inner,← Ψ.image_closure,i.closure_core_eq wall.ref.oi]
    exact mem_image_of_mem _ (Or.inr (mem_range_self z))
  rw [← e,← wall.last,← wall.outer,← Ψ.image_closure,o.closure_core_eq wall.ref.oo]
  exact mem_image_of_mem _ (Or.inr (mem_range_self z))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
