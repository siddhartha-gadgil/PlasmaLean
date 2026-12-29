/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPatch

/-! # Unit patches protected to the limit of the approximation times -/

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

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}

variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T} {P' : ℝ}
    {b : Space} {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell} {A : ℝ}
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior
open Average (Spacetime)

namespace Solution
variable {pt : (0:ℝ) ≤ 10}
    (d : Solution v pw pl e 10 pt P P₀ R N Q L s rate f₀ 10)

theorem patch_on (g : d.Traced u) (pa : 0 ≤ A) (lt : A < 10)
    (r : ReferenceCell v.a s P 10 L Y V') (m : 0 ≤ M)
    (bd : ∀ t ∈ Icc 0 10, ∀ z, value Y t z ∈ Icc 0 M)
    (initial : phaseDistance 0 b 12 f₀ Y 0 = 0)
    (quiet : WaveZone.Stationary (field v pw pl) b 13) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 A), ∀ᵐ x ∂volume.restrict (ball b 1), u t x = V' t := by
  have ref := cell_prefix r lt.le
  obtain ⟨D,C,hD,hC,cost⟩ := residual_cost (Lift.physical L s v.a.p P) (P.loss+shift P)
    (charges e) ref.smooth ref.compact
  have z := ceilingRhs_limit (charges e) A (P.A+A*N) C 12 D L d.thin
    (tendsto_const_nhds (x:=(0:ℝ)))
  refine d.patch_cells lt g ref m (fun _ i => bd _ (Icc_subset_Icc_right lt.le i)) z ?_
  filter_upwards [d.reach A lt,d.thin.eventually (gt_mem_nhds zero_lt_one)] with n hn j
  have cap (t : ℝ) (ht : t ∈ Icc 0 A) : ∀ᵐ z ∂ν, L < ‖z.2.2‖ → (d.run n).f t z = 0 :=
    ((d.run n).support t (Icc_subset_Icc_right hn ht)).mono fun _ o y =>
      o (fun w => y.not_ge (mem_closedBall_zero_iff.mp w))

  have budget (t : ℝ) (ht : t ∈ Icc 0 A) : P.A+t*N ≤ P.A+A*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right ht.2 (d.run n).source.safe.growth) _
  have a : WaveZone.Stationary (field v pw pl) (0+b) (12+d.ε n) := by
    obtain ⟨V,W,k,l,s⟩ := quiet
    rw [zero_add]
    have h : 12+d.ε n ≤ 13 := by linarith
    exact ⟨V,W,k,WaveZone.restrict_zero h l,WaveZone.restrict_zero h s⟩
  have h := near ((d.run n).full.prefix pa lt.le) (d.pos n)
    ref.smooth ref.compact ref.radial cost hD hC ref.agrees ref.ode cap ref.mem ref.cap
    (field_ae v pw pl) 0 b a (d.unit n) (d.pos n).le le_rfl (by linarith) budget (d.pos n)
    (show 1 ≤ 12-d.ε n-A by linarith)
  rw [(d.run n).full.initial,initial] at h
  exact fun t ht => (h t ht).1

end Solution

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
