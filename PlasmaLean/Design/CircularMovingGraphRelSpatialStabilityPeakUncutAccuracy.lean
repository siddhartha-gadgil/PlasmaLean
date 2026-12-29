/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUncutEstimate

/-! # Uniform gain and release accuracy before the choice of the angular law -/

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

/-- The same gain and time-uniform release accuracy hold over the
entire singular angular class at this fixed solver threshold. This is
an estimate on all complete solutions and their actual traces. -/
def Guaranteed (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (e : ℝ) (P : Parameters) (P₀ N Q L : ℝ) :=
  ∃ K M Z : ℝ, 0 ≤ K ∧ 0 ≤ M ∧ 0 ≤ Z ∧
    ∀ η > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
      ∀ {R amp : ℝ}, amp ∈ Icc (0:ℝ) σ →
      ∀ {s : Sensors} {rate : Fin 6 → ℝ → ℝ}, Sample.Singular L rate →
      ∀ r : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L s rate Λ amp,
        ∀ f, Traced r f → Both r f (K*Λ^3*amp^2+M*Λ^2) ∧
          (∀ t ∈ Icc (0:ℝ) 10, |released v Λ a.p P f t - target v x y t| ≤
            deviation v Z K M amp Λ⁻¹) ∧ deviation v Z K M amp Λ⁻¹ < η ∧
          Yield v Λ amp a.p P f ∧ Absorbed Λ f (released v Λ a.p P f 10)

theorem Preset.uncut_accuracy (j : Preset x y P P₀ N Q)
    (w : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (bd : LaunchCap.Bounds v H C₀) (ch : Continuous H) (inner : (core v.R v.z).Nonempty)
    (e : ℝ) (ql : Q < L) :
    Guaranteed v H x y e P P₀ N Q L := by
  obtain ⟨K,M,Z,k,m,z,g⟩ := j.uncut_estimate w bd ch e ql
  refine ⟨K,M,Z,k,m,z,?_⟩
  intro η pe
  obtain ⟨ρ,pρ,good⟩ := margin inner x y Z K M pe
  refine ⟨min ρ 0.001,⟨lt_min pρ (by norm_num),min_le_right ..⟩,?_⟩
  filter_upwards [g,good,eventually_gt_atTop 0] with Λ estimate close pl R amp ha s rate sg r f tr
  obtain ⟨v₀,err⟩ := estimate sg r f tr
  obtain ⟨q,m⟩ := close amp ⟨ha.1,ha.2.trans (min_le_left ..)⟩
  have high : Yield v Λ amp a.p P f := by
    have p : 0 < preparation v amp :=
      mul_pos (by norm_num) (mul_pos (by linarith [ha.1]) (pulseVolume_pos inner))
    apply (lt_div_iff₀ p).mpr
    refine m.trans_le (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    linarith only [(abs_le.mp (err 10 (by norm_num))).1]
  exact ⟨v₀,err,q,high,j.uncut_gain inner ql pl ⟨ha.1,ha.2.trans (min_le_right ..)⟩ tr high⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
