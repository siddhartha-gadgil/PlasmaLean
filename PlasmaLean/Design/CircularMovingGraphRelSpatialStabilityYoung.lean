/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityLayers

/-! # An arbitrary relative error plus a surface charge for each zone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


variable {Z : Set Space} {K₀ M₀ : ℝ}

/-- Integrated Young inequality. The free parameter trades an
arbitrarily small volume term against a larger surface coefficient. -/
theorem CellsClose.young (p : 0 < δ) (fd : volume Z ≠ ⊤)
    (j : CellsClose u V' Z t (K₀*volume.real Z*tol^2 + M₀*Λ^2))
    (m : StronglyMeasurable (u t)) (small : K₀*tol^2 ≤ δ^2) :
    (∫ z in Z, ‖u t z - V' t‖) ≤ δ*volume.real Z + M₀/(2*δ)*Λ^2 := by
  let f := fun z => ‖u t z - V' t‖
  have : IsFiniteMeasure (volume.restrict Z) := ⟨by simpa using fd.lt_top⟩
  have i : IntegrableOn f Z :=
    ((memLp_two_iff_integrable_sq
      (m.sub stronglyMeasurable_const).norm.aestronglyMeasurable).mpr j.1).integrable (by norm_num)
  have h : IntegrableOn (fun _ => δ^2) Z := integrableOn_const fd
  have b : (∫ z in Z, 2*δ*f z) ≤ ∫ z in Z, f z ^ 2 + δ^2 :=
    integral_mono_ae (i.const_mul _) (j.1.add h)
      (ae_of_all _ fun z => by
        change 2*δ*f z ≤ f z ^ 2 + δ^2
        nlinarith [sq_nonneg (f z - δ)])
  rw [integral_const_mul,integral_add j.1 h,setIntegral_const,smul_eq_mul] at b
  have v := mul_le_mul_of_nonneg_left small (show 0 ≤ volume.real Z from measureReal_nonneg)
  have d : 2*δ*(M₀/(2*δ)*Λ^2) = M₀*Λ^2 := by field_simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*δ by positivity)
  unfold f at b
  linarith only [j.2,b,v,d]

theorem relative_radius (K : ℝ) (p : 0 < δ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ tol ∈ Icc (0:ℝ) σ, K*tol^2 ≤ δ^2 := by
  have n : ∀ᶠ x : ℝ in 𝓝 (0:ℝ), K*x^2 < δ^2 :=
    (show Continuous (fun x : ℝ => K*x^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using pow_pos p 2))
  obtain ⟨ε,pe,e⟩ := Metric.mem_nhds_iff.mp n
  refine ⟨ε/2,half_pos pe,fun x hx => (e (show x ∈ ball (0:ℝ) ε from ?_)).le⟩
  rw [mem_ball_zero_iff,Real.norm_of_nonneg hx.1]
  linarith [hx.2]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
