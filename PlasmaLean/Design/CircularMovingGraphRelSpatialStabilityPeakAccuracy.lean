/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakLaunched

/-! # Phase and gain estimates for every pulse with the common kinetic data -/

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


namespace Stability.Peak

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}


open PhaseData


variable {C₀ : ℝ} {α : Fin 6 → ℝ}

theorem Preset.settings (j : Preset x y P P₀ N Q) (ql : Q < L)
    {F : ℝ} (fl : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F) :
    Settings (Sensors.radial _ j.radial F hi) P P.A P₀ L c :=
  ⟨j.hc,j.hq,j.hQ.trans ql.le,le_add_of_nonneg_right (mul_nonneg (by norm_num) j.hn),
    le_rfl,rfl,fun z hz => Transfer.Window.outer_plateau _ j.radial F z
      ((mem_closedBall_zero_iff.mp hz).trans fl)⟩

theorem Preset.accuracy (j : Preset x y P P₀ N Q)
    (w : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (bd : LaunchCap.Bounds v H C₀) (ch : Continuous H) (inner : (core v.R v.z).Nonempty)
    (e : ℝ) (pos : ∀ i, 0 ≤ α i) (ql : Q < L) {F : ℝ} (fl : L ≤ F)
    (hi : Rel.Collision.A+7000 ≤ F) {η : ℝ} (pe : 0 < η) :
    ∃ K M : ℝ, ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ in atTop, ∀ {R amp : ℝ},
      amp ∈ Icc (0:ℝ) σ → ∀ r : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L
          (Sensors.radial _ j.radial F hi) (fun i s => α i/s^3) Λ amp,
        ∀ f, Traced r f → Both r f (K*Λ^3*amp^2+M*Λ^2) ∧
          (∀ t ∈ Icc (0:ℝ) 10, |released v Λ a.p P f t - target v x y t| < η) ∧
          Absorbed Λ f (released v Λ a.p P f 10) := by
  have s₀ := j.settings ql fl hi
  obtain ⟨D,pD,stable⟩ := pair w s₀ j.shared e
  obtain ⟨K,M,_,_,g⟩ := through bd s₀ j.shared e N pD
  obtain ⟨ρ,pρ,good⟩ := margin inner x y
    (eventFactor (Sensors.radial _ j.radial F hi) a.p P L) K M pe
  refine ⟨K,M,min ρ 0.001,⟨lt_min pρ (by norm_num),min_le_right ..⟩,?_⟩
  filter_upwards [g,good,eventually_gt_atTop 0] with Λ estimate close pl R amp ha r f tr
  have sg := (cube_rates pos rfl L).2.2
  have z := (estimate r (stable r pl)).both s₀ j.shared j.radial ch sg pl tr
  have err := z.release s₀ j.shared le_rfl j.radial pl tr
  obtain ⟨q,m⟩ := close amp ⟨ha.1,ha.2.trans (min_le_left ..)⟩
  refine ⟨z,fun t ht => (err t ht).trans_lt q,?_⟩
  have high : Yield v Λ amp a.p P f := by
    have p : 0 < preparation v amp :=
      mul_pos (by norm_num) (mul_pos (by linarith [ha.1]) (pulseVolume_pos inner))
    apply (lt_div_iff₀ p).mpr
    refine m.trans_le (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    linarith only [(abs_le.mp (err 10 (by norm_num))).1]
  exact high.absorbed inner s₀ j.shared pl tr ⟨ha.1,ha.2.trans (min_le_right ..)⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
