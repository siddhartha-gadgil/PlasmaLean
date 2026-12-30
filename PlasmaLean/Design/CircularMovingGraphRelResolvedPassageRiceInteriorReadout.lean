/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceInteriorCompact

/-! # A lower signal on every admissible interval after one second -/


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

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}
open Gross.Tree Gross.Transition
namespace IntervalTest
variable {Δ δ s : ℝ}
namespace Interior
variable {a₀ : Preparation}

theorem window_in (hs : 1 ≤ s) (q : Δ ≤ 1) (h : s+Δ ≤ 10) :
    Icc (s-Δ) (s+Δ) ⊆ I :=
  Icc_subset_Icc (by linarith : (0:ℝ) ≤ s-Δ) h

theorem Band.total {ξ : Zone a₀ c 1} (band : Band ξ i n (Icc 1 10))
    (hs : 1 ≤ s) (q : 0 < Δ) (h : s+Δ ≤ 10) :
    ENNReal.ofReal (band.count*Δ) ≤
      ∫⁻ t in Icc (s-Δ) (s+Δ), Gross.phase ξ i t band.cell := by
  have z : Icc s (s+Δ) ⊆ Icc (s-Δ) (s+Δ) :=
    Icc_subset_Icc (sub_le_self _ q.le) le_rfl
  have a : Icc s (s+Δ) ⊆ Icc (1:ℝ) 10 := Icc_subset_Icc hs h
  rw [ENNReal.ofReal_mul band.positive.le,
    show ENNReal.ofReal Δ = volume (Icc s (s+Δ)) by rw [Real.volume_Icc,add_sub_cancel_left],
    ← setLIntegral_const]
  exact (setLIntegral_mono' measurableSet_Icc (fun t k => band.mass t (a k))).trans
    (lintegral_mono_set z)

theorem readout (r₀ : Patch k U) (ck : Smooth k) (i : Fin 4)
    (band : Band x i (Rapid.normal r₀.m r₀.origin) (Icc 1 10))
    {c₂ : ℝ} (q₂ : 0 < c₂)
    (o : IsOpen V) (sub : V ⊆ k.Ω)
    (locality : ∀ z ∈ V, r₀.η z = 1 ∧
      dist (Rapid.normal r₀.m z) (Rapid.normal r₀.m r₀.origin) < band.ε)
    (r : Measurement d) (h : d.Preserved y r.cells)
    (obs : ObservationDomain v W w Λ A D)
    (core : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (hs : 1 ≤ s) (hΔ : s+Δ ≤ 10)
    (ht : Scale t Δ) {f : ℝ → ℝ} (reg : ContDiff ℝ ∞ f)
    (slope : ∀ z, 0 ≤ deriv f z)
    (cos : ∀ z, deriv f z ≠ 0 → (1:ℝ)/2 ≤ Real.cos (frequencyAt (SI.light*Λ) t Δ * z))
    (weight : ENNReal.ofReal c₂ ≤ ∫⁻ z in V, ENNReal.ofReal (deriv f (r₀.m.localize k.h z)))
    (ig : IntegrableOn (displayed r₀ i (SI.light*Λ) t Δ f)
      (slab (Icc (s-Δ) (s+Δ))) (occupied D r.system i 0 10)) :
    (band.speed/2 * band.count * c₂) * (SI.light*Λ)^2 * Real.sqrt Δ / Real.sqrt t ≤
      ∫ u in slab (Icc (s-Δ) (s+Δ)), displayed r₀ i (SI.light*Λ) t Δ f u
        ∂occupied D r.system i 0 10 := by
  have q : Gross.region V (SI.light*Λ) ⊆ protectedSI v W w Λ := by
    rintro _ ⟨z,hz,rfl⟩
    exact physical_region d.length core ⟨z,sub hz,rfl⟩
  have l := mul_pos light_pos d.length
  have mf : Measurable (fun z => deriv f (r₀.m.localize k.h z)) :=
    ((reg.continuous_deriv (by simp)).comp (r₀.m.regular ck.level).continuous).measurable
  let G := displayed r₀ i (SI.light*Λ) t Δ f
  let H := fun z : Space => ENNReal.ofReal (deriv f (r₀.m.localize k.h z))
  let a := band.speed/(2*order t Δ)/(SI.light*Λ)
  have ng : 0 ≤ᵐ[(occupied D r.system i 0 10).restrict (slab (Icc (s-Δ) (s+Δ)))] G :=
    ae_of_all _ (displayed_nonneg l ht slope cos r₀ i)
  have u := band.moving
  have p₀ := ht.positive
  have pa : 0 ≤ a := by unfold a; positivity
  have e : (band.speed/2 * band.count * c₂) * (SI.light*Λ)^2 * Real.sqrt Δ / Real.sqrt t =
      a * (((SI.light*Λ)^3*c₂)*(band.count*Δ)) := by
    rw [mul_div_assoc,← ht.ratio]
    unfold a
    field_simp
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae ng),
    ofReal_integral_eq_lintegral_ofReal ig ng,e,ENNReal.ofReal_mul pa,
    ENNReal.ofReal_mul (mul_pos (pow_pos l 3) q₂).le,ENNReal.ofReal_mul (pow_pos l 3).le]
  have b := weighted_time r h obs.regular l o.measurableSet band.regular.measurableSet
    q (q.trans obs.inner) H mf.ennreal_ofReal i (U:=band.cell)
    measurableSet_Icc (window_in hs ht.small hΔ)
  have a₀ := ((mul_le_mul_left (mul_le_mul_right weight (ENNReal.ofReal ((SI.light*Λ)^3)))
    (ENNReal.ofReal (band.count*Δ))).trans (mul_le_mul_right (band.total hs ht.pos hΔ) _)).trans_eq b.symm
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
        (band.transverse _ hp _ near t ht.strength))
  simp

end Interior
end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
