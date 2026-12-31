/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumFiniteScale

/-! # The normalized finite-exposure range is a closed interval -/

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


def normalized (Y : ℝ → ℝ) (R t : ℝ) := perSquare Y t / (min 1 (R*t))^2

def finiteImage (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (P : MaxwellGroup.State →L[ℝ] H) (U : ℝ) :=
  level P '' finiteSet d₀ U

theorem finite_band (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (P : MaxwellGroup.State →L[ℝ] H) (l : 0 ≤ U) :
    ∃ a ∈ Icc (0:ℝ) 1, ∃ b ∈ Icc (0:ℝ) 1,
      level P (path d₀ U a) ≤ level P (path d₀ U b) ∧
      finiteImage d₀ P U = Icc (level P (path d₀ U a)) (level P (path d₀ U b)) := by
  have l₀ : Continuous (fun x : ℝ => (U,x)) := continuous_const.prodMk continuous_id'
  have y : MapsTo (fun x : ℝ => (U,x)) (Icc (0:ℝ) 1)
      (Ici 0 ×ˢ Icc (0:ℝ) 1) := fun _ h => ⟨l,h⟩
  have w := (path_cont d₀).comp l₀.continuousOn y
  change ContinuousOn (path d₀ U) (Icc (0:ℝ) 1) at w
  have c : Continuous (level P) := continuous_const.mul (P.continuous.norm.pow 2)
  have x := c.comp_continuousOn w
  obtain ⟨a,y,g⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) x
  obtain ⟨b,z,f⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) x
  refine ⟨a,y,b,z,g z,?_⟩
  rw [finiteImage,finiteSet,image_image]
  refine Subset.antisymm ?_ (isPreconnected_Icc.intermediate_value y z x)
  rintro _ ⟨t,i,rfl⟩
  exact ⟨g i,f i⟩

theorem Series.normalized_eq (s : Series d₀ R) (a : Icc (0:ℝ) R) (u : 0 < R)
    (m : Readout d₀ (s.pulse a) P Y G) (i : t ∈ Ioc (0:ℝ) 10) :
    level P (s.scaled t a) = normalized Y R t := by
  rw [level,Series.scaled,map_smul,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr (le_min zero_le_one (mul_pos u i.1).le)),inv_mul_eq_div,
    normalized,perSquare,m.energy t i,energyRate,energyRate,div_pow,← mul_div_assoc]

theorem finite_image (q : 0 ≤ U) (p : 0 < η) (d₀ : BalancedPulse b W S w Λ L F hi rate) :
    ∃ N ≥ (1:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1, ∃ δ > (0:ℝ),
    ∀ t ∈ Ioc (0:ℝ) σ, ∀ R ≥ N, |R*t-U| ≤ δ →
    ∀ s : Series d₀ R, Near (Set.range (s.scaled t)) (finiteSet d₀ U) η ∧
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {P : MaxwellGroup.State →L[ℝ] H}, ‖P‖ ≤ 1 →
      Near (level P '' Set.range (s.scaled t)) (finiteImage d₀ P U) η := by
  obtain ⟨ε,k,f⟩ := energy_close p (Relaxation.ceiling_pos d₀)
  obtain ⟨N,u,σ,l,δ,i,b⟩ := finite_scale d₀ q (lt_min p k)
  refine ⟨N,u,σ,l,δ,i,?_⟩
  intro t i R y g s
  have z := Series.finite_near (zero_lt_one.trans_le (u.trans y)) (b t i R y g s)
  constructor
  · exact ⟨fun A x => (z.forward A x).imp fun _ w =>
      ⟨w.1,w.2.trans (min_le_left ..)⟩,fun B x => (z.backward B x).imp fun _ w =>
        ⟨w.1,w.2.trans (min_le_left ..)⟩⟩
  intro H _ _ P o
  apply z.image
  rintro A _ ⟨a,x,rfl⟩ v
  rw [dist_eq_norm] at v
  have y := (contraction o _).trans (v.trans (min_le_right ..))
  rw [map_sub] at y
  rw [Real.dist_eq]
  exact f _ _ (norm_nonneg _) (norm_nonneg _)
    ((contraction o _).trans (path_bound d₀ q x))
    ((abs_norm_sub_norm_le ..).trans y)

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
