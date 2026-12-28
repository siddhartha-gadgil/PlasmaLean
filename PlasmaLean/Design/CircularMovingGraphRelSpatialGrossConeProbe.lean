/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeEvolve

/-! # Causal test functions and the spatial flux bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Cone
open scoped Interval

variable {D W : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g k : Space → ℝ} {f : ℝ × Space → ℝ}


def clock (f : ℝ × Space → ℝ) (z : ℝ × Space) := fderiv ℝ f z (1,0)

theorem smooth_clock (c : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (clock f) :=
  (c.fderiv_right (by simp)).clm_apply contDiff_const

/-- A moving observation with nonnegative slope in all causal directions.
Both frozen tests, the weight and its time derivative, are interior. -/
structure Probe (D : Set Space) (a b : ℝ) (f : ℝ × Space → ℝ) : Prop where
  regular : ContDiff ℝ ∞ f
  inside : ∀ t ∈ Icc a b, tsupport (slice f t) ⊆ D
  rate : ∀ t ∈ Icc a b, tsupport (slice (clock f) t) ⊆ D
  direction : ∀ z : ℝ × Space, ∀ (r : ℝ) (v : Space), ‖v‖ ≤ SI.light*r →
    0 ≤ fderiv ℝ f z (r,v)

theorem clock_deriv (c : ContDiff ℝ ∞ f) (x : Space) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f (u,x)) (clock f (t,x)) t := by
  have e : HasDerivAt (fun u : ℝ => (u,x)) ((1:ℝ),(0:Space)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact HasFDerivAt.comp_hasDerivAt (l:=f) t
    (c.differentiable (by simp) (t,x)).hasFDerivAt e

theorem pair (c : ContDiff ℝ ∞ f) (t : ℝ) (x : Space) (r : ℝ) (v : Space) :
    fderiv ℝ f (t,x) (r,v) =
      slice (clock f) t x * r + fderiv ℝ (slice f t) x v := by
  have e := (hasFDerivAt_const t x (𝕜:=ℝ)).prodMk (hasFDerivAt_id x (𝕜:=ℝ))
  have h : fderiv ℝ (slice f t) x v = fderiv ℝ f (t,x) (0,v) := by
    have u := ((c.differentiable (by simp) (t,x)).hasFDerivAt.comp x e).fderiv
    change fderiv ℝ (f ∘ _) x v = _
    rw [u]
    rfl
  rw [h,show (r,v) = r • ((1:ℝ),(0:Space)) + (0,v) from by simp,map_add,map_smul,
    smul_eq_mul,mul_comm r]
  rfl

theorem flux_lower (d : Regular D) (sub : D ⊆ W) (h : Channel W M ρ S J)
    (q : Probe D a b f) (ht : t ∈ Icc a b) (hs : s ∈ I) :
    -testMass (slice (clock f) t) ρ s ≤ testFlux (slice f t) J s := by
  have z := h.density s hs
  have e : testFlux (slice f t) J s =
      ∫ x in D, fderiv ℝ (slice f t) x (J s x) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport (slice f t) from fun u => hx (q.inside _ ht u))]
      rfl).symm
  rw [e,restrict_test (q.rate t ht),← integral_neg]
  refine integral_mono_ae (integrable_mul d (smooth (smooth_clock q.regular) t).continuous z.1
    (ae_restrict_of_ae_restrict_of_subset sub z.2)).neg
    (h.toBalance.integrable_test d sub hs (smooth q.regular t)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (h.speed s hs)] with x m
  have l := q.direction (t,x) _ _ m
  rw [pair q.regular] at l
  linarith

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
