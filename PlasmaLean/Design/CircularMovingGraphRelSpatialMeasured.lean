/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCeiling

/-! # Realizing uniformly bounded field representatives for every complete run -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped ENNReal ContDiff RealInnerProductSpace
variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}




open Pulse.Spatial

/-- A common bound for measured SI field representatives, simultaneously
for every radius and every solution in the full-duration family. -/
theorem CompleteRun.observed (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (mh : Measurable H) (pl : Q < L) (h : ∀ i, Measurable (rate i))
    (sg : Pulse.Sample.Singular L rate) (P : Parameters) (N e : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {a : Rel.Kernel.Preparation} {c : ℝ} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
        {P₀ R tol : ℝ} {s : Sensors} (r : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L s rate Λ tol)
        (D : Set Space), ∃ d : Observed D (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J K,
          d.Every := by
  obtain ⟨K,pk,m⟩ := CompleteRun.field_ceiling b wall (by norm_num : (0:ℝ) < 10) pl h sg P N e
  refine ⟨K,pk,?_⟩
  filter_upwards [m] with Λ z a c x y P₀ R tol s r D
  exact Observed.of_bound (mh.comp (show Measurable (Dilation.back Λ) by
    unfold Dilation.back; fun_prop)) pk r.whole.continuous (z r D)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
