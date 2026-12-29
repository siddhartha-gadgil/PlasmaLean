/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularResponse

/-! # Intrinsic launch data for the regular response -/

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



variable {W' : Set Space} {L' : ℝ} {rate' : Fin 6 → ℝ → ℝ}
    (d : BalancedPulse b W S w Λ L F hi rate)
    (d' : BalancedPulse b W' S w Λ L' F hi rate')

/-- All solutions with these spatial data use one collision response.
Their regularized cutoffs and scattering rates can differ. -/
theorem regular_congr :
    regularSlope d =ᵐ[Species.ν] regularSlope d' := by
  have h : d.profile.data.total = d'.profile.data.total :=
    Lp.ext <| (d.profile.data.law.and d'.profile.data.law).mono fun _ p => p.1.trans p.2.symm
  have i : reaction₀ d =ᵐ[Species.ν] reaction₀ d' := by
    unfold reaction₀
    conv_rhs => arg 3; rw [← h]
    exact collision_fixed _ (sensor_box d) _ _ _
  exact i.sub EventuallyEq.rfl

def uncutCurrent (q : ℝ) (H : Species.Phase → ℝ) (z : Space) :=
  ∫ p, H (z,p) • Species.weight masses (charges q) p ∂Species.μ

def intercept : MaxwellGroup.State :=
  let f := uncutCurrent (chargeUnit ε) (regularSlope d)
  if h : MemLp f 2 volume then h.toLp f else 0


theorem intercept_ae (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    ⇑(intercept d') =ᵐ[volume] currentPart (chargeUnit ε) L (regularSlope dc) := by
  obtain ⟨j,m,e⟩ := matched_phase r p
  have g : currentPart (chargeUnit ε) L (regularSlope dc) =ᵐ[volume]
      uncutCurrent (chargeUnit ε) (regularSlope d') := by
    filter_upwards [uncut_part (chargeUnit ε) j (inherited m e),
      Measure.ae_ae_of_ae_prod (regular_congr dc d')] with z h o
    exact h.2.trans (integral_congr_ae (o.mono fun _ w => by simp only [w]))
  have u := (currentPart_bound (chargeUnit ε) L j).1.ae_eq g
  simp only [intercept,dite_eq_left u]
  exact u.coeFn_toLp.trans g.symm

/-- The time-null choices in a strong slope cannot alter the coefficient. -/
theorem CurrentSlope.unique (f : CurrentSlope I V A) (g : CurrentSlope I V B) : A = B := by
  obtain ⟨u,h,f⟩ := f
  obtain ⟨w,k,g⟩ := g
  apply tendsto_nhds_unique_of_frequently_eq f g
  apply (nhdsGT_basis _).frequently_iff.mpr
  intro i p
  let J := Ioo 0 (min (10:ℝ) i)
  have o : volume J ≠ 0 := by
    rw [show J = _ from rfl,Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min (by norm_num) p))).ne'
  have : NeZero (volume.restrict J) := ⟨by simpa using o⟩
  have j : ∀ᵐ t ∂volume.restrict J, u t = w t :=
    ae_restrict_of_ae_restrict_of_subset
      (show J ⊆ Ioc (0:ℝ) 10 from fun _ e => ⟨e.1,(lt_min_iff.mp e.2).1.le⟩) (h.symm.trans k)
  obtain ⟨s,e,l⟩ := ((ae_restrict_mem measurableSet_Ioo).and j).exists
  exact ⟨s,⟨e.1,(lt_min_iff.mp e.2).2⟩,by simp only [l]⟩

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
