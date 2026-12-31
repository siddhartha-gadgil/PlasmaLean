/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumInterval

/-! # Continuous exposure profiles down to zero exposure -/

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


def divided (d₀ : BalancedPulse b W S w Λ L F hi rate) (i : Fin 6) (s : ℝ) :=
  if s = 0 then Relaxation.slope d₀.profile.data i
  else s⁻¹ • Relaxation.average d₀.profile.data i s

theorem divided_cont (d₀ : BalancedPulse b W S w Λ L F hi rate) (i : Fin 6) :
    ContinuousOn (divided d₀ i) (Ici 0) := by
  intro t ht
  rw [← insert_Ioi,continuousWithinAt_insert]
  rcases (show 0 ≤ t from ht).eq_or_lt with h|h
  · subst t
    rw [ContinuousWithinAt,show divided d₀ i 0 = Relaxation.slope d₀.profile.data i
      by simp [divided] ]
    apply (small_slope d₀.profile.data i).congr'
    filter_upwards [self_mem_nhdsWithin] with t h
    simp only [divided,ite_eq_right (ne_of_gt h)]
  have k : ContinuousOn (fun t : ℝ => t⁻¹ • Relaxation.average d₀.profile.data i t)
      (Ioi 0) :=
    (continuousOn_id.inv₀ (fun _ h => ne_of_gt h)).smul
      ((average_cont _ _).mono Ioi_subset_Ici_self)
  exact (k.congr (fun _ o => ite_eq_right (ne_of_gt o))) t h

/-- The parameter `x` is the first active fraction. The second is
`1-x`. The scale agrees with both endpoint regimes. -/
def path (d₀ : BalancedPulse b W S w Λ L F hi rate) (u x : ℝ) :=
  max 1 u •
    (x • divided d₀ 0 (u*x) + (1-x) • divided d₀ 2 (u*(1-x)))

theorem path_zero (d₀ : BalancedPulse b W S w Λ L F hi rate) (x : ℝ) :
    path d₀ 0 x = tangent d₀.profile.data x (1-x) := by
  simp [path,divided,Relaxation.tangent]

theorem weight (d₀ : BalancedPulse b W S w Λ L F hi rate) (i : Fin 6) (x : ℝ) (h : 0 < U) :
    x • divided d₀ i (U*x) = U⁻¹ • Relaxation.average d₀.profile.data i (U*x) := by
  by_cases q : x = 0
  · simp [q,Relaxation.average_zero]
  rw [divided,ite_eq_right (mul_ne_zero h.ne' q),smul_smul,mul_inv_rev,
    ← mul_assoc,mul_inv_cancel₀ q,one_mul]

theorem path_pos (d₀ : BalancedPulse b W S w Λ L F hi rate) (x : ℝ) (h : 0 < U) :
    path d₀ U x =
      (min 1 U)⁻¹ • Relaxation.profile d₀.profile.data (U*x) (U*(1-x)) := by
  rw [path,weight d₀ _ _ h,weight d₀ _ _ h,← smul_add,smul_smul]
  rcases le_total 1 U with p|p
  · rw [max_eq_right p,min_eq_left p,mul_inv_cancel₀ h.ne',inv_one];rfl
  rw [max_eq_left p,min_eq_right p,one_mul];rfl

theorem path_cont (d₀ : BalancedPulse b W S w Λ L F hi rate) :
    ContinuousOn (fun z : ℝ × ℝ => path d₀ z.1 z.2)
      (Ici 0 ×ˢ Icc (0:ℝ) 1) := by
  have x : Continuous (fun z : ℝ × ℝ => 1-z.2) := continuous_const.sub continuous_snd
  let Z := (Ici (0:ℝ) ×ˢ Icc (0:ℝ) 1)
  have v : ContinuousOn (fun z : ℝ × ℝ => divided d₀ 0 (z.1*z.2)) Z :=
    (divided_cont d₀ 0).comp (continuous_fst.mul continuous_snd).continuousOn
      (fun _ h => mul_nonneg h.1 h.2.1)
  have w : ContinuousOn (fun z : ℝ × ℝ => divided d₀ 2 (z.1*(1-z.2))) Z :=
    (divided_cont d₀ 2).comp (continuous_fst.mul x).continuousOn
      (fun _ h => mul_nonneg h.1 (sub_nonneg.mpr h.2.2))
  exact (continuous_const.max continuous_fst).continuousOn.smul
    ((continuous_snd.continuousOn.smul v).add (x.continuousOn.smul w))

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
