/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupCore

/-! # Essential supremum Lipschitz bounds for the birth and loss densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Supremum

open Rel.Kernel Rel.Kernel.Local
variable {P : Parameters} {u v : Cell} {δ L C : ℝ}


private theorem domination {m n r : Measure Space}
    [IsFiniteMeasure m] [IsFiniteMeasure n] [IsFiniteMeasure r]
    (a : m ≪ volume) (b : n ≪ volume) (p : 0 ≤ C)
    (u : r ≤ ENNReal.ofReal C • volume) (h : m ≤ n+r) :
    ∀ᵐ x, birthDensity m x ≤ birthDensity n x + C := by
  have q : r ≪ volume := (Measure.absolutelyContinuous_of_le u).trans Measure.smul_absolutelyContinuous
  have d : birthDensity m ≤ᵐ[volume] birthDensity n + birthDensity r := by
    apply ae_le_of_forall_setIntegral_le (birth_population m).finite
      ((birth_population n).finite.add (birth_population r).finite)
    intro s _ _
    simp only [Pi.add_apply]
    rw [integral_add (birth_population n).finite.restrict (birth_population r).finite.restrict]
    simp only [birthDensity,Measure.setIntegral_toReal_rnDeriv a,
      Measure.setIntegral_toReal_rnDeriv b,Measure.setIntegral_toReal_rnDeriv q,measureReal_def]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (h s)).trans_eq
      (by rw [add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)])
  filter_upwards [d,Rel.Kernel.Local.birth_bound p u] with x hx l
  exact hx.trans (add_le_add_right l.2 _)

private theorem outlet_le {out : Outcome} (o : Outlet out) (P : Parameters)
    (c : 0 < C)
    (k : (draws.restrict (active P.c)).map (Function.uncurry out) ≤ ENNReal.ofReal C • volume)
    (d : 0 ≤ δ) (h : Close u v δ) :
    ∀ᵐ x, Reaction.density P out u x ≤
      Reaction.density P out v x + (P.K*(2*P.A)*C)*δ := by
  let M := P.K*(2*P.A)*δ
  let r := ENNReal.ofReal M • (draws.restrict (active P.c)).map (Function.uncurry out)
  have pk := P.nonneg.1
  have pa := P.hA
  have p : 0 ≤ M := by unfold M; positivity
  have i : r ≤ ENNReal.ofReal (P.K*(2*P.A)*C*δ) • volume := by
    rw [show P.K*(2*P.A)*C*δ = M*C by unfold M; ring,ENNReal.ofReal_mul p,← smul_smul]
    exact _root_.smul_le_smul_left _ k
  have : IsFiniteMeasure r := by
    constructor
    rw [show r = _ from rfl,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  obtain ⟨m,a,_⟩ := o.regular P u
  obtain ⟨n,b,_⟩ := o.regular P v
  apply domination a b (by positivity) i
  have j : ∀ᵐ y ∂draws.restrict (active P.c),
      ENNReal.ofReal (pairDensity (scaledRate P.c P.q) (feed P u 0) (feed P u 1) y.1) ≤
      ENNReal.ofReal (pairDensity (scaledRate P.c P.q) (feed P v 0) (feed P v 1) y.1) +
      ENNReal.ofReal M := by
    filter_upwards [ae_restrict_of_ae (event_ae (h.pair P))] with y hy
    exact (ENNReal.ofReal_le_ofReal (by unfold M; linarith only [(abs_le.mp hy).2])).trans
      ENNReal.ofReal_add_le
  rw [Reaction.law,Reaction.law,gain_active,gain_active,Emitter.cloud,Emitter.cloud]
  refine le_trans (Measure.map_mono (withDensity_mono j) o.cont.measurable) ?_
  erw [withDensity_add_right (fun x : Draw =>
    ENNReal.ofReal (pairDensity (scaledRate P.c P.q) (feed P v 0) (feed P v 1) x.1))
    (measurable_const (a:=ENNReal.ofReal M)),Measure.map_add _ _
    o.cont.measurable,withDensity_const,Measure.map_smul _ o.cont.measurable.aemeasurable]

theorem outlet {out : Outcome} (o : Outlet out) (P : Parameters) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u v : Cell} {δ : ℝ}, 0 ≤ δ → Close u v δ →
      ∀ᵐ x, |Reaction.density P out u x - Reaction.density P out v x| ≤ K*δ := by
  obtain ⟨C,p,w⟩ := o.compression
  have pk := P.nonneg.1
  have pa := P.hA
  refine ⟨P.K*(2*P.A)*C,by positivity,?_⟩
  intro u v δ d h
  filter_upwards [outlet_le o P p (w _) d h,outlet_le o P p (w _) d h.symm] with x i j
  exact abs_le.mpr (by constructor <;> linarith only [i,j])

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
