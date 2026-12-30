/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassAllBand
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassPositiveFlow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassNeighbourhood
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassIntegral
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitDomain

/-! # Post-birth transverse readout at an arbitrary scattering strength -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

theorem Patch.readout_all (r₀ : Patch k U) (ck : Smooth k) (i : Fin 4)
    (band : ThermalBand x i (Rapid.normal r₀.m r₀.origin))
    {c₂ : ℝ} (q₂ : 0 < c₂)
    (o : IsOpen V) (sub : V ⊆ k.Ω)
    (locality : ∀ z ∈ V, r₀.η z = 1 ∧
      dist (Rapid.normal r₀.m z) (Rapid.normal r₀.m r₀.origin) < band.ε)
    (r : Measurement d) (h : d.Preserved y r.cells)
    (obs : ObservationDomain v W w Λ A D)
    (core : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (ht : 1 ≤ t) {f : ℝ → ℝ} (s : ContDiff ℝ ∞ f)
    (slope : ∀ z, 0 ≤ deriv f z)
    (cos : ∀ z, deriv f z ≠ 0 → (1:ℝ)/2 ≤ Real.cos (((SI.light*Λ)*Real.sqrt t)*z))
    (weight : ENNReal.ofReal c₂ ≤ ∫⁻ z in V, ENNReal.ofReal (deriv f (r₀.m.localize k.h z)))
    (ig : Integrable (displayed r₀ i (SI.light*Λ) t f)
      (occupied D r.system i 0 10)) :
    (band.speed/2 * band.count * c₂) / Real.sqrt t * (SI.light*Λ)^2 ≤
      ∫ u, displayed r₀ i (SI.light*Λ) t f u
        ∂occupied D r.system i 0 10 := by
  have q : Gross.region V (SI.light*Λ) ⊆ protectedSI v W w Λ := by
    rintro _ ⟨z,hz,rfl⟩
    exact physical_region d.length core ⟨z,sub hz,rfl⟩
  have l := mul_pos light_pos d.length
  have mf : Measurable (fun z => deriv f (r₀.m.localize k.h z)) :=
    ((s.continuous_deriv (by simp)).comp (r₀.m.regular ck.level).continuous).measurable
  let G := displayed r₀ i (SI.light*Λ) t f
  let H := fun z : Space => ENNReal.ofReal (deriv f (r₀.m.localize k.h z))
  let a := band.speed/(2*Real.sqrt t)/(SI.light*Λ)
  have ng : 0 ≤ᵐ[occupied D r.system i 0 10] G :=
    ae_of_all _ (displayed_nonneg l ht slope cos r₀ i)
  have u := band.moving
  have pa : 0 ≤ a := by unfold a; positivity
  have e : (band.speed/2 * band.count * c₂) / Real.sqrt t * (SI.light*Λ)^2 =
      a * (((SI.light*Λ)^3*c₂)*band.count) := by
    unfold a
    have pt := one_pos.trans_le ht
    field_simp
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae ng),
    ofReal_integral_eq_lintegral_ofReal ig ng,e,ENNReal.ofReal_mul pa,
    ENNReal.ofReal_mul (mul_pos (pow_pos l 3) q₂).le,ENNReal.ofReal_mul (pow_pos l 3).le]
  have b := weighted_occupation r h obs.regular l o.measurableSet measurableSet_ball
    q (q.trans obs.inner) H mf.ennreal_ofReal i (U:=ball band.centre band.radius)
  have a₀ := ((mul_le_mul_left (mul_le_mul_right weight (ENNReal.ofReal ((SI.light*Λ)^3)))
    (ENNReal.ofReal band.count)).trans (mul_le_mul_right band.mass _)).trans_eq b.symm
  refine (mul_le_mul_right a₀ _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only [test]
  split
  · next h =>
      obtain ⟨hz,hp⟩ := h
      rw [region_eq l] at hz
      obtain ⟨one,near⟩ := locality _ hz
      unfold H
      rw [← ENNReal.ofReal_mul pa]
      exact ENNReal.ofReal_le_ofReal (displayed_floor r₀ i z l ht slope cos band.moving.le one
        (band.transverse _ hp _ near t ht))
  simp

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
