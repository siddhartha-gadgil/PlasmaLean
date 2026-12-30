/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAxisReduce

/-! # Sign of the polarized average with anisotropic tritium -/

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


namespace Helium

open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)

variable {p q j e l : Space} {κ : ℝ} {f : ℝ → ℝ}
  {D T g : Space → ℝ} {P : Parameters} {u : Cell}

namespace Axis

theorem compare {x y a c u v : ℝ} (c₀ : 0 ≤ c) (b : a*x ≤ y) (d : a*y ≤ x)
    (u₀ : u ≤ 0) (v₀ : v ≤ 0) :
    (c*x*((u-a*v)/4) + c*y*((v-a*u)/4))/2 ≤ 0 := by
  have b₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr d) u₀
  have b₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b) v₀
  linarith only [mul_nonpos_of_nonneg_of_nonpos c₀ (add_nonpos b₁ b₂)]

def applyBoth (R : Space ≃ₗᵢ[ℝ] Space) (z : Space × Space) := (R z.1,R z.2)

theorem preserve (R : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (applyBoth R) incidentVolume incidentVolume :=
  R.measurePreserving.prod R.measurePreserving

theorem compare_nonpos (a : Fuel D T g j) (w : Weight f) (P : Parameters)
    (h : (1+κ/24)*‖j-e‖^2 ≤ ‖j+e‖^2) (k : 0 ≤ κ)
    (iso : ∀ p q : Space, ‖p‖ = ‖q‖ → |T p - T q| ≤ κ / 24 * T q) :
    (∫ z, signed P D T e f z ∂incidentVolume) ≤ 0 := by
  obtain ⟨R,x,hx,c,b⟩ := swap w k (j+e) (j-e) h
  obtain ⟨d,n⟩ := reduction a w P e
  obtain ⟨_,r⟩ := average (preserve R) d (G:=fun z =>
    (polar P g T j e f z + polar P g T j e f (applyBoth R z))/2) (fun _ => rfl)
  rw [n,r]
  apply integral_nonpos
  rintro ⟨p,q⟩
  have rt : scaledRate P.c P.q (R p,R q) = scaledRate P.c P.q (p,q) :=
    Mild.Column.Sheet.rate R P.c P.q (p,q)
  simp only [polar,applyBoth,rt,a.gRad (R p) p (R.norm_map _),(b p q).1,(b p q).2]
  by_cases t : accepted P.c (p,q) = 0
  · simp [scaledRate,t]
  have u : accepted P.c (R p,R q) ≠ 0 := by
    intro v
    have j := Mild.Column.Sheet.rate R P.c 1 (p,q)
    change scaledRate _ _ (R p,R q) = scaledRate _ _ (p,q) at j
    exact t (by simpa [scaledRate,v] using j.symm)
  have m := mul_nonneg P.hq (accepted_range P.hc (p,q)).1
  exact compare (mul_nonneg m (a.gPos p))
    (relative hx c (a.tPos _) (iso q (R q) (R.norm_map q).symm))
    (relative hx c (a.tPos _) (iso _ _ (R.norm_map q)))
    (w.paired_nonpos t _) (w.paired_nonpos u _)

end Axis

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
