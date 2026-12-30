/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDevicePhysical

/-! # Joint realization on the physical device -/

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
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Flight.Species Kernel Mild.Pulse.Spatial

variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

/-- The pressure correction remains a free parameter. The relative smallness
and symmetry of this correction suffice for a neutral positive launch with
the prescribed physical magnetic current. Balancing its divergence against
the residual magnetic force is a separate problem. -/
structure LaunchResult (J : Gaps u) (z : Zone a c N) (q w L Rₘ C K D : ℝ)
    (S : Space → Space →ₗ[ℝ] Space) : Prop where
  seeds : ∃ d : SpatialLaunch z q Rₘ C K (gas v w L) (J.state w L S),
    ∀ᵐ x, (∫ y, d.total (x,y) * charges q y.1 ∂Flight.Species.μ) = 0 ∧
      Flight.Species.current masses (charges q) masses_pos d.total x =
        electric (fieldCurl (Traces.physical v w L) x)
  bulk : ∀ x t, Bulk ((J.input S).dilate L) w 32 28.8 x t →
    (∀ y, |launch z q (J.state w L S) (x,y) - distribution z t y| ≤ D*(w/L)) ∧
    (((J.input S).dilate L).S x = 0 → ∀ y, launch z q (J.state w L S) (x,y) = distribution z t y)
  regular : ContDiff ℝ ∞ (Traces.physical v w L)
  solenoidal : ∀ x, fieldDiv (Traces.physical v w L) x = 0
  off : ∀ x ∉ thickening w (expand L (faces v)),
    Traces.physical v w L x + v.H (L⁻¹ • x) = v.v.field v.H (L⁻¹ • x) ∧
    fieldCurl (Traces.physical v w L) x = 0

theorem Gaps.realize_device (J : Gaps u) (z : Zone a c N) (hq : 0 < q) (K₀ : ℝ) :
    ∃ w₀ Rₘ C K D : ℝ, 0 < w₀ ∧ 0 < Rₘ ∧ 0 < C ∧ 0 < K ∧ 0 < D ∧
      ∀ w : ℝ, w₀ ≤ w → ∀ᶠ L : ℝ in atTop, ∀ S, Correction J (w/L) K₀ S →
        LaunchResult J z q w L Rₘ C K D S := by
  obtain ⟨R,δ,M,p,pδ,_,f⟩ := J.valid K₀
  obtain ⟨w₀,Rₘ,C,K,D,g,b,c,d,e,t⟩ :=
    realize z hq (a:=32) (b:=28.8) (by norm_num) (by norm_num) p M
  refine ⟨w₀,Rₘ,C,K,D,g,b,c,d,e,?_⟩
  intro w hw
  have pw := g.trans_le hw
  filter_upwards [t w hw,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (w/δ)] with L h pl k
  intro S s
  have a : w/L ≤ δ :=
    (div_le_iff₀ pl).mpr (by rw [mul_comm]; exact (div_le_iff₀ pδ).mp k)
  obtain ⟨⟨l⟩,j⟩ := h _ (f _ ⟨div_pos pw pl,a⟩ S s)
  exact ⟨⟨l,J.maxwell pw pl l⟩, j u.support,physical_smooth v pw pl,physical_div v pw pl,
    fun _ n => ⟨physical_unchanged pw pl n,physical_off pw pl u n⟩⟩

/-- The zero correction is included. It realizes the required moments
even before force balance is imposed. -/
theorem prepared_device (v : Device τ β) (z : Zone a c N) {ε : ℝ} (p : 0 < ε) :
    ∃ (u : Traces v) (J : Gaps u), ∀ K₀ ≥ (0 : ℝ),
    ∃ w₀ Rₘ C K D : ℝ, 0 < w₀ ∧ 0 < Rₘ ∧ 0 < C ∧ 0 < K ∧ 0 < D ∧
      ∀ w : ℝ, w₀ ≤ w → ∀ᶠ L : ℝ in atTop,
        LaunchResult J z (chargeUnit ε) w L Rₘ C K D 0 ∧
        ∀ S, Correction J (w/L) K₀ S →
          LaunchResult J z (chargeUnit ε) w L Rₘ C K D S := by
  obtain ⟨u⟩ := traces v
  obtain ⟨J⟩ := gaps u
  refine ⟨u,J,?_⟩
  intro K₀ h
  obtain ⟨w₀,Rₘ,C,K,D,g,b,c,d,e,t⟩ :=
    J.realize_device z (Mild.Pulse.Spatial.charge_pos p) K₀
  refine ⟨w₀,Rₘ,C,K,D,g,b,c,d,e,?_⟩
  intro w hw
  filter_upwards [t w hw,eventually_gt_atTop (0:ℝ)] with L a pl
  exact ⟨a 0 (Correction.zero J (div_pos (g.trans_le hw) pl).le h),a⟩

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
