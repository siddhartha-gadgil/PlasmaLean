/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeField
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBalancedPulse

/-! # The launch preceding all rapid scattering choices -/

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
open SheetRun
open Pulse.Discrepancy.Exterior Pulse.Exterior Column
open Pulse.Discrepancy Pulse.Transport Pulse.Discrepancy.Comparison
open Average (Spacetime)

variable {τ β e T P₀ R N Q L S A : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors}
    {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {w Λ : ℝ} {pw : 0 < w} {pl : 0 < Λ} {f₀ : Total}
    {α : ℕ → Fin 6 → ℝ}

open Mollifier
namespace WallPhysical

variable {c M F : ℝ} {u : Traces v} {J : Gaps u} {x : Zone v.a c 1}
    {b : Family J x e M 10} {W : Set Space} {D : ℝ → Ray.MatrixField}

/-- The fixed preparation, containing the actual stress and current balances.
There is no distance condition on the coil or on the future history. -/
structure Loaded (b : Family J x e M 10) (W : Set Space)
    (D : ℝ → Ray.MatrixField) (w Λ : ℝ) where
  width : 0 < w
  length : 0 < Λ
  thin : w ≤ Λ
  stress : Correction J (w/Λ) M (D (w/Λ))
  profile : Profile J x e w Λ b.Rₘ b.C b.K b.D (D (w/Λ))
  initial : LaunchStress.Initial v x W e w Λ b.Rₘ (b.C*b.K) b.D M
    (launch x e (J.state w Λ (D (w/Λ))))

/-- Existence of a single matched preparation under just the geometric
and initial-profile calibration requirements. -/
theorem load (b : Family J x e M 10) (d : Fitted J W M D)
    (hw : b.w₀ ≤ w) :
    ∀ᶠ Λ in atTop, Nonempty (Loaded b W D w Λ) := by
  have pw := b.positive.2.2.2.2.1.trans_le hw
  filter_upwards [b.profile w hw,d.ready w pw] with Λ h z
  obtain ⟨pl,j,i⟩ := h
  obtain ⟨_,corr,ini⟩ := z
  obtain ⟨a⟩ := i _ corr
  exact ⟨⟨pw,pl,j,corr,a,ini x b.positive.2.2.2.1 a.result⟩⟩
variable (d : Loaded b W D w Λ) {hi : Rel.Collision.A+7000 ≤ F}

abbrev Loaded.Evolution (L : ℝ) {F : ℝ} (hi : Rel.Collision.A+7000 ≤ F)
    (α : Fin 6 → ℝ) :=
  Free v d.width d.length e 10 (by norm_num) b.P b.P₀ b.R b.N b.Q L
    (Sensors.radial _ b.box F hi) (fun i r => α i / r^3) d.profile.data.total 10

/-- Eventual fullness only along the canonical zero-mesh sequence suffices
to remove both kinetic and Maxwell regularization. -/
theorem Loaded.extract {α : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ α i) (ql : b.Q < L)
    (fl : L ≤ F)
    {δ₀ : ℝ} (j : 0 < δ₀)
    (span : ∀ {δ : ℝ} {k : MaxwellGroup.Kernel},
      k.UnitAt δ → 0 < δ → δ ≤ δ₀ →
      ∀ r : Run v d.width d.length e 10 (by norm_num) b.P b.P₀ b.R b.N b.Q L
        (Sensors.radial _ b.box F hi) d.profile.data.total k (cube_meas α) δ, r.time = 10) :
    Nonempty (d.Evolution L hi α) := by
  let ε (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have pe (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have ph (n : ℕ) : ε n ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have thin : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

  let k (n : ℕ) := MaxwellGroup.Kernel.regularizer (pe n)
  have unit (n : ℕ) : (k n).UnitAt (ε n) := MaxwellGroup.Kernel.regularizer_unit _
  obtain ⟨r⟩ := Classical.nonempty_pi.mpr
    (fun n => b.run (by norm_num) d.profile d.thin d.width d.length ql fl hi
      (k n) (cube_meas α) (pe n))
  obtain ⟨ct,pr,sg⟩ := SheetRun.cube_rates ha
    (show (fun i t => α i/t^3) = _ from rfl) L
  obtain ⟨_,_,_,_,_,m,_,pq,_⟩ := b.compatible
  refine Run.free r unit ph pe thin ct pr sg ((m.trans_le pq).trans ql) fl
    (by norm_num) le_rfl ?_
  intro t ht
  filter_upwards [thin.eventually (ge_mem_nhds j)] with n hn
  exact ht.le.trans_eq (span (unit n) (pe n) hn (r n)).symm

end WallPhysical

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
