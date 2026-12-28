/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityGap

/-! # Vessel discrepancy from closed-time phase stability and collar volume -/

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

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}

theorem Survey.collar (q : Survey v W B d D Λ) (pl : 0 < Λ) :
    (∫ z in q.E, (scaledOuter v (SI.light*Λ))ᶜ.indicator (fun _ => (1:ℝ)) z) =
      (SI.light*Λ)^3 * (volume.real (core v.S v.w) * Cuts.increment (SI.light*Λ)) := by
  have m := q.tested.cuts.reg_O.op.measurableSet
  rw [setIntegral_indicator m.compl,setIntegral_const,smul_eq_mul,mul_one,← Set.sdiff_eq,
    measureReal_sdiff q.tested.cuts.sub_O m q.tested.cuts.reg_E.bd.measure_lt_top.ne,
    q.tested.volume_eq,Dilation.volume_scale (mul_pos Spatial.light_pos pl) v.dom.oo.measurableSet]
  ring

theorem section_sub {D E : Set Space} (i : Integrable (sectionGap u V' D t)) :
    (∫ z in E, sectionGap u V' D t z) ≤ ∫ z, sectionGap u V' D t z :=
  setIntegral_le_integral i (ae_of_all _ fun _ =>
    indicator_nonneg (fun _ _ => norm_nonneg _) _)

theorem Both.small {K₀ M₀ : ℝ}
    (est : Both r u (K₀*Λ^3*tol^2 + M₀*Λ^2))
    (tr : Traced r u) (pl : 0 < Λ) (q : Survey v W B d D Λ)
    (p : deviation v (Species.μ.real (allSlots L)*6) K₀ M₀ tol Λ⁻¹ +
        volume.real (core v.S v.w)*Cuts.increment (SI.light*Λ) ≤ δ) :
    Small q x y u δ := by
  intro t ht
  have m : StronglyMeasurable (u t) :=
    tr.meas.comp_measurable (measurable_const.prodMk measurable_id)
  have a : Measurable (Dilation.back Λ) := by unfold Dilation.back; fun_prop
  have fi : volume (scaledInner v Λ) ≠ ⊤ :=
    (measure_lt_top_mono subset_closure (Dilation.scale_compact pl v.dom.ci).measure_lt_top).ne
  have fo : volume (scaledOuter v Λ) ≠ ⊤ :=
    (measure_lt_top_mono subset_closure (Dilation.scale_compact pl v.dom.co).measure_lt_top).ne
  obtain ⟨i,bi⟩ := (est.1.cells t ht).section_bound m (v.dom.oi.measurableSet.preimage a)
    fi pl (Dilation.volume_scale pl v.dom.oi.measurableSet)
  obtain ⟨o,bo⟩ := (est.2.cells t ht).section_bound m
    ((v.dom.oo.measurableSet.preimage a).diff (v.dom.oi.measurableSet.preimage a))
    (ne_top_of_le_ne_top fo (measure_mono sdiff_subset)) pl
    (Dilation.volume_scale pl (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet))
  have j : IntegrableOn ((scaledOuter v (SI.light*Λ))ᶜ.indicator (fun _ => (1:ℝ))) q.E :=
    (integrableOn_const q.tested.cuts.reg_E.bd.measure_lt_top.ne).indicator
      q.tested.cuts.reg_O.op.measurableSet.compl
  refine ⟨(i.integrableOn.add o.integrableOn).add j,?_⟩
  unfold gap
  erw [integral_add (i.integrableOn.add o.integrableOn) j,integral_add i.integrableOn o.integrableOn,
    q.collar pl]
  refine (add_le_add (add_le_add ((section_sub i).trans bi) ((section_sub o).trans bo))
    le_rfl).trans ?_
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pow_pos (mul_pos Spatial.light_pos pl) 3).le
  unfold deviation at p
  linarith only [p,Real.sqrt_nonneg (volume.real (core v.R v.z) *
    (Species.μ.real (allSlots L)*6*(K₀*tol^2+M₀*Λ⁻¹))),
    Real.sqrt_nonneg (volume.real (core v.S v.w \ core v.R v.z) *
    (Species.μ.real (allSlots L)*6*(K₀*tol^2+M₀*Λ⁻¹)))]

/-- Any required absolute error per reference volume admits one fixed
positive perturbation radius at all sufficiently large dilations. -/
theorem small_radius (inner : (core v.R v.z).Nonempty)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (L K₀ M₀ : ℝ) (p : 0 < δ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ Λ : ℝ in atTop, ∀ tol ∈ Icc (0:ℝ) σ,
      deviation v (Species.μ.real (allSlots L)*6) K₀ M₀ tol Λ⁻¹ +
        volume.real (core v.S v.w)*Cuts.increment (SI.light*Λ) ≤ δ := by
  obtain ⟨r,pr,f⟩ := margin inner x y (Species.μ.real (allSlots L)*6) K₀ M₀ (half_pos p)
  have s : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  have m : Tendsto (fun Λ => volume.real (core v.S v.w)*Cuts.increment (SI.light*Λ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,Cuts.increment,mul_zero] using
      (((tendsto_rpow_neg_atTop (show (0:ℝ)<1/3 by norm_num)).comp s).const_mul
        (volume.real (core v.S v.w)))
  refine ⟨r,pr,?_⟩
  filter_upwards [f,m.eventually (gt_mem_nhds (half_pos p))] with Λ h k a e
  exact (add_le_add (h a e).1.le k.le).trans_eq (add_halves δ)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
