/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCone

/-! # Observed fields converge to the physical forced Maxwell solution -/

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

/-- Exact Maxwell evolution in the energy space before imposing
a representative for observations. The fixed coil field cancels in
the comparison with the launch state. -/
def field (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol) :=
  forced (r.run 0).u₀ (fun s => -r.J s)

/-- Observe the same subsequence used in the nonlinear weak solution.
The time and radius do not affect the subsequence. -/
theorem response (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (b : Space) (d : ℝ) {A : ℝ} (i : A ∈ Ico (0:ℝ) 10) :
    Response (fun n => (r.run n).pos.le) r.k (fun n => prefixHistory (r.run n).le (r.run n).u)
      (fun _ => 0) r.z b d A (r.run 0).u₀ (Pulse.sourceMoment masses (charges e) L r.g) := by
  have box (n) : P.A+(r.run n).time*N ≤ P.A+10*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (r.run n).le (r.run n).source.safe.growth) _
  have cf n : P.A+(r.run n).time*N ≤ stopBudget P 10 N := (box n).trans (le_max_left _ _)
  apply r.sample.response (src:=fun n => (r.run n).source.prefix (r.run n).le)
    (M:=fun _ => P.A) (N:=fun _ => N) (P:=fun _ => Q) (R:=fun _ => Λ * R)
    (δ:=r.ε) (p:=fun n => (r.run n).pos.le) (D:=fun n => (r.run n).D)
    (x:=fun n => (r.run n).w) (Y:=fun n => (r.run n).u₀)
    (u:=fun n => prefixHistory (r.run n).le (r.run n).u)
    (fun n => (r.run n).pulse) i r.unit r.thin cf
  have eq (n) := (common_launch (P:=P) (r.run n).nominal (r.run 0).nominal).2
  simp only [eq,neg_zero,MaxwellGroup.Kernel.moved_zero]
  exact tendsto_const_nhds

/-- The localization of the forced limit on the full space agrees with
the limit of the observed histories on the same ball. -/
theorem observed (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (b : Space) (d : ℝ) {A : ℝ} (i : A ∈ Ico (0:ℝ) 10) :
    ∃ W : ℕ → ℝ → MaxwellGroup.State,
      (∀ n t, ∀ᵐ y, W n t y = (r.k (r.z n)).observe
        (MaxwellGroup.extend (r.run (r.z n)).pos.le
          (prefixHistory (r.run (r.z n)).le (r.run (r.z n)).u) t) y) ∧
      ∀ t ∈ Icc (0:ℝ) A, Tendsto (fun n => localization b d (W n t))
        atTop (𝓝 (localization b d (field r t))) := by
  obtain ⟨G,j,m,W,e,l⟩ := response r b d i
  refine ⟨W,by simpa only [zero_add] using e,?_⟩
  intro t ht
  have h : ∀ᵐ s ∂volume.restrict (Ioc 0 A), ∀ᵐ x, x ∈ ball b (d+A) →
      G s x = r.J s x := by
    filter_upwards [m,ae_mono (Measure.restrict_mono
      (Ioc_subset_Ioc_right i.2.le) le_rfl) r.law.current] with s h k
    filter_upwards [h,k] with x a b l
    rw [a,b,indicator_of_mem (ball_subset_ball (by linarith) l)]
  have a := local_eq (FieldData.cone_agree ht j r.law.timeInt.integrableOn
    (V:=(r.run 0).u₀) (V':=(r.run 0).u₀) (ae_of_all _ fun _ _ => rfl) h)
  rw [map_sub,sub_eq_zero] at a
  unfold field
  rw [← a]
  exact l.tendsto_at ht

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
