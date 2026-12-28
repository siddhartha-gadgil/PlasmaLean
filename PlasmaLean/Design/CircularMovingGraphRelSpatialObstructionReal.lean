/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialObstructionJump
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallGap
public import PlasmaLean.Design.CircularMovingGraphRelSpatialLaunch

/-! # Real magnetic projections of the forced Maxwell orbit -/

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
    {P₀ R N Q L : ℝ} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse PhaseData Spatial Cuts

variable {ε C : ℝ} (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
open Kirchhoff

namespace MeteredRun

theorem source_real :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), RealState (-r.run.J t) := by
  filter_upwards [r.run.whole.current] with t e
  rw [real_iff,map_neg,neg_inj]
  apply Lp.ext
  filter_upwards [bar.coeFn_compLpL (r.run.J t),e] with z i j
  rw [conjugate,i,j,sourceMoment,← bar.integral_comp_comm
    (Discrepancy.Exterior.flow_int masses_pos _ _)]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smul,Species.weight,map_smul]
  have f (v : Space) : bar (Species.electric v) = Species.electric v := by
    ext l
    fin_cases l <;> simp [Species.electric,bar_apply]
  rw [f]

theorem orbit_real {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    RealState (forced (r.run.run 0).u₀ (fun s => -r.run.J s) t) := by
  apply free_real
  have c : IntervalIntegrable (fun s => -r.run.J s) volume 0 t :=
    r.run.whole.timeInt.neg.intervalIntegrable
  rw [real_iff,interaction,map_add,(real_iff _).mp (r.run.run 0).nominal.1.2.1,
    ← conjugate.intervalIntegral_comp_comm (back_int c)]
  congr 1
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)
    r.source_real] with s p
  exact (real_iff _).mp (free_real p _)

theorem projection {u w : MaxwellGroup.State}
    (p : RealState w) (b : ∀ᵐ z, ∃ B, u z = magnetic B)
    (e : ∀ᵐ z, readB (w z) = readB (u z)) :
    w - reverse w = u + u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub w (reverse w),reverse_ae w,Lp.coeFn_add u u,p,b,e]
    with z i j k real h f
  obtain ⟨B,h⟩ := h
  rw [i,k,Pi.sub_apply,Pi.add_apply,j,h]
  rw [h,RelBackground.read_magnetic] at f
  rw [← f]
  ext l
  fin_cases l <;> apply Complex.ext <;> simp [parity,magnetic,readB,real]

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
