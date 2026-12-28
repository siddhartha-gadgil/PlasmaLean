/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityGain

/-! # Uniform kinetic and field bounds before taking a weak limit -/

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

/-- A relative ball of launches gives one constant for all comparison
balls, admissible scales and complete runs. The initial ball needs
a light travel margin and clearance from both current sheets. -/
theorem regularized (ref : ReferenceCell a s P 10 L Y V') (e : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {tol Λ P₀ R N Q d J : ℝ} {b : Space}
      {rate : Fin 6 → ℝ → ℝ} {pt : (0:ℝ) ≤ 10}
      (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol),
      0 ≤ d → d+10 < J →
      (∀ z : Phase, z.1 ∈ ball b J →
        particles x y 1 (scaledInner v Λ) (scaledOuter v Λ) z = value Y 0 z.2) →
      closedBall b (J+1) ⊆ Dilation.back Λ ⁻¹' away v →
      ∃ Z : ℕ → ℝ, Tendsto Z atTop (𝓝 (A * volume.real (ball b J) * tol^2)) ∧
        ∀ᶠ n in atTop, Near 0 b d 10 pt Y (r.k n) (r.run n).u₀ (r.run n).u (r.run n).f (Z n) := by
  obtain ⟨D,C,hD,hC,cost⟩ := residual_cost (Lift.physical L s a.p P)
    (P.loss+Transfer.Sensors.shift P) (charges e) ref.smooth ref.compact
  refine ⟨gain (charges e) 10 C D L (V' 0),gain_nonneg ..,?_⟩
  intro tol Λ P₀ R N Q d J b rate pt r pd room hit clear
  refine ⟨_,gain_limit (charges e) 10 (P.A+10*N) C J D L tol b (V' 0) r.thin,?_⟩
  filter_upwards [r.full,r.thin.eventually (gt_mem_nhds
    (show (0:ℝ) < J-(d+10) by linarith))] with n hn g
  have cap (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) : ∀ᵐ z ∂ν, L < ‖z.2.2‖ → (r.run n).f t z = 0 :=
    ((r.run n).support t (Icc_subset_Icc_right hn.ge ht)).mono fun _ o y =>
      o (fun w => y.not_ge (mem_closedBall_zero_iff.mp w))
  have budget (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) : P.A+t*N ≤ P.A+10*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right ht.2 (r.run n).source.safe.growth) _
  have j : closedBall (0+b) (J+r.ε n) ⊆ Dilation.back Λ ⁻¹' away v := by
    rw [zero_add]
    exact (closedBall_subset_closedBall (add_le_add le_rfl (r.le n))).trans clear
  have m := near (r.run n).full (r.pos n) ref.smooth ref.compact ref.radial
    cost hD hC ref.agrees ref.ode cap ref.mem ref.cap
    (r.run n).nominal.2.2.1 0 b ((r.run n).nominal.2.2.2 _ _ j)
    (r.unit n) (r.pos n).le le_rfl (by linarith) budget (r.pos n)
    (show d ≤ J-r.ε n-10 by linarith)
  rw [(r.run n).full.initial] at m
  have z : (0:ℝ) ∈ Icc (0:ℝ) 10 := by norm_num
  have h := launch_bound b J tol (r.run n).relative
    ((r.base_at_launch n).mono fun z hz hb => hz.trans (hit z hb)) (ref.mem _ z) (ref.agrees _ z)
  intro t ht
  obtain ⟨i,j,k⟩ := m t ht
  exact ⟨i.trans (monotone h),j.trans (monotone h),k.trans (monotone h)⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
