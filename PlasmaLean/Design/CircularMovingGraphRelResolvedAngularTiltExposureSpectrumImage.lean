/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumSeries
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationVisiblePeak

/-! # Uniform Hausdorff approximation of normalized readouts -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure
namespace Spectrum

namespace Timing
open Onset.Relaxation Sensor
variable {α : Fin 6 → ℝ} {Y : ℝ → ℝ} {a c C r R σ η U E : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {G : ℝ}
  {d₀ : BalancedPulse b W S w Λ L F hi rate}
variable {j g : ℝ} {m : ℝ → ℝ}


theorem Near.image {X Z : Set MaxwellGroup.State}
    (k : Near X Z η) (f : MaxwellGroup.State → ℝ)
    (h : ∀ A, ∀ B ∈ Z, dist A B ≤ η → dist (f A) (f B) ≤ g) :
    Near (f '' X) (f '' Z) g := by
  constructor
  · rintro _ ⟨A,u,rfl⟩
    obtain ⟨B,y,w⟩ := k.forward A u
    exact ⟨_,⟨B,y,rfl⟩,h A B y w⟩
  rintro _ ⟨B,y,rfl⟩
  obtain ⟨A,u,w⟩ := k.backward B y
  exact ⟨_,⟨A,u,rfl⟩,by rw [dist_comm];exact h A B y (by rwa [dist_comm])⟩

theorem simultaneous (d₀ : BalancedPulse b W S w Λ L F hi rate) (p : 0 < η) :
    ∃ U ≥ (1:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) σ, ∀ R : ℝ, U ≤ R*t →
    ∀ s : Series d₀ R, Near (s.velocities t) (limitSet d₀) η ∧
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {P : MaxwellGroup.State →L[ℝ] H}, ‖P‖ ≤ 1 →
      Near (level P '' s.velocities t) (level P '' limitSet d₀) η := by
  obtain ⟨ε,k,f⟩ := energy_close p (Relaxation.ceiling_pos d₀)
  obtain ⟨U,u,σ,l,b⟩ := maxwell_range d₀ (lt_min p k)
  refine ⟨U,u,σ,l,?_⟩
  intro t i R y s
  have z := (b t i R y).near s
  constructor
  · exact ⟨fun A x => (z.forward A x).imp fun _ w =>
      ⟨w.1,w.2.trans (min_le_left ..)⟩,fun B x => (z.backward B x).imp fun _ w =>
        ⟨w.1,w.2.trans (min_le_left ..)⟩⟩
  intro H _ _ P o
  apply z.image
  intro A B j v
  rw [dist_eq_norm] at v
  have a := (contraction o _).trans (v.trans (min_le_right ..))
  rw [map_sub] at a
  rw [Real.dist_eq]
  exact f _ _ (norm_nonneg _) (norm_nonneg _)
    ((contraction o _).trans ((limit_bound j).trans (le_max_left ..)))
    ((abs_norm_sub_norm_le ..).trans a)

theorem Series.total (s : Series d₀ R) (i : t ∈ Ioc (0:ℝ) 10) :
    level project '' s.velocities t =
      Set.range fun a => perSquare (electricJoules (s.pulse a)) t := by
  rw [Series.velocities,← range_comp]
  congr 1
  ext a
  exact ((total_readout d₀ (s.measured a) (s.positive a)).energy t i).symm

theorem Series.window (s : Series d₀ R) (i : t ∈ Ioc (0:ℝ) 10)
    (m : MeasurableSet D) (y : D ⊆ expand Λ v.W) {e : Space} (z : ‖e‖ = 1) :
    level (Sensor.probe D e) '' s.velocities t =
      Set.range fun a => perSquare (measuredJoules (s.pulse a) D e (s.measured a)) t := by
  rw [Series.velocities,← range_comp]
  congr 1
  ext a
  exact ((window_readout d₀ (s.measured a) m y z).energy t i).symm

theorem limit_probe (d₀ : BalancedPulse b W S w Λ L F hi rate) (D : Set Space) (e : Space) :
    level (Sensor.probe D e) '' limitSet d₀ =
      Icc (critical d₀ (Sensor.probe D e)) (level (Sensor.probe D e) (current₀ d₀)) := by
  by_cases u : Sensor.probe D e (current₀ d₀) = 0
  · have k (A) (x : A ∈ limitSet d₀) : level (Sensor.probe D e) A = 0 := by
      simp [level,energyRate,probe_vanishes (limit_order x).1 u]
    obtain ⟨i,r,y⟩ := weaker d₀ (Sensor.probe D e)
    rw [← y,show plateau d₀ (Sensor.probe D e) i = 0 from k _ (share_mem d₀ r),
      k _ (current_mem d₀),Icc_self]
    apply Subset.antisymm
    · rintro _ ⟨A,x,rfl⟩
      exact k _ x
    exact singleton_subset_iff.mpr ⟨_,current_mem d₀,k _ (current_mem d₀)⟩
  exact limit_image (visible_probe u)

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
