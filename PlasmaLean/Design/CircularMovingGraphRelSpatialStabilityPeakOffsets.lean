/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakAllSlabs

/-! # Recovering a sharp spatial reading almost everywhere without angular scattering -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

open Stability.Peak MeteredRun Flights GraphMetric.Dilation
variable {κ : ℝ≥0} {ρ A : ℝ}



theorem ae_width_limit {f : ℝ → ℝ} (h : Integrable f) :
    ∀ᵐ z : ℝ, Tendsto (Offset.mean f z) (𝓝[>] 0) (𝓝 (f z)) := by
  have m : Tendsto (fun d : ℝ => -d) (𝓝[>] 0) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (f:=fun d : ℝ => -d) (s:=Ioi 0) (continuous_neg.tendsto 0)),
      by filter_upwards [self_mem_nhdsWithin] with d hd using neg_neg_of_pos hd⟩
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral h.locallyIntegrable] with z a
  have l := (a 0).tendsto_slope_zero_right
  have u := (a 0).tendsto_slope_zero_left.comp m
  have k := (l.add u).div_const 2
  rw [show (f z + f z)/2 = f z by ring] at k
  refine k.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  change 0 < b at hb
  rw [Offset.mean,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : z-b ≤ z+b),
    ← intervalIntegral.integral_interval_sub_left
      (h.intervalIntegrable (a:=0) (b:=z+b)) (h.intervalIntegrable (a:=0) (b:=z-b))]
  simp only [Function.comp_apply,smul_eq_mul,sub_eq_add_neg]
  field_simp
  ring

theorem instant_ae (he : 0 < ε) (pl : 0 < Λ) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z, instantCurrent r z t = amperes r t z ∧
      Tendsto (Offset.mean (amperes r t) z) (𝓝[>] 0) (𝓝 (instantCurrent r z t)) := by
  filter_upwards [ae_width_limit (amperes_integrable r he pl ht)] with z h
  exact ⟨h.limUnder_eq,by rwa [instantCurrent,h.limUnder_eq]⟩

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
