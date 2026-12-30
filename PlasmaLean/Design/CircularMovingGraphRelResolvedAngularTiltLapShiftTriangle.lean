/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapShiftSlice

/-! # Fubini with a moving retarded endpoint -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt


open RelJump

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)


variable {b : Kernel} {K : Space → ℝ} {t ξ s : ℝ}

namespace Triangle

variable {G : ℝ → Ray → ℝ → ℝ}

def Joint (G : ℝ → Ray → ℝ → ℝ) (t : ℝ) :=
  ContinuousOn (fun z : ℝ × Ray × ℝ => G z.1 z.2.1 z.2.2)
    (Icc 0 t ×ˢ univ ×ˢ Icc 0 t)

theorem integrable (h : Joint G t) :
    Integrable (Function.uncurry (clip G t))
      ((volume.restrict (Icc 0 t)).prod (sphereLaw.prod (volume.restrict (Icc 0 t)))) := by
  have e : Function.uncurry (clip G t) =
      {z : ℝ × Ray × ℝ | z.1+z.2.2 ≤ t}.indicator
        (fun z : ℝ × Ray × ℝ => G z.1 z.2.1 z.2.2) := by
    ext z
    simp [Function.uncurry,clip,Set.indicator]
  have m : MeasurableSet {z : ℝ × Ray × ℝ | z.1+z.2.2 ≤ t} :=
    measurableSet_le (measurable_fst.add measurable_snd.snd) measurable_const
  rw [e]
  apply Integrable.indicator _ m
  have a := Measure.prod_restrict (μ:=sphereLaw) (ν:=volume) univ (Icc 0 t)
  rw [Measure.restrict_univ] at a
  rw [a,Measure.prod_restrict]
  exact ContinuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_univ.prod isCompact_Icc)) h

theorem swap (h : Joint G t) (pt : 0 ≤ t) :
    let H := fun u => ∫ w : Ray, (∫ s in (0:ℝ)..(t-u), G u w s) ∂sphereLaw
    IntervalIntegrable H volume 0 t ∧
    (∫ u in (0:ℝ)..t, H u) =
      ∫ w : Ray, (∫ s in (0:ℝ)..t,
        ∫ u in (0:ℝ)..(t-s), G u w s) ∂sphereLaw := by
  intro H
  let μ := volume.restrict (Icc 0 t)
  have i := integrable h
  have e : (fun u => ∫ z, clip G t u z ∂sphereLaw.prod μ) =ᵐ[μ] H := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,i.prod_right_ae] with u a b
    refine (integral_prod _ b).trans ?_
    exact integral_congr_ae (ae_of_all _ (clip_left G a))
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le pt).mpr
    (i.integral_prod_left.congr e),?_⟩
  rw [intervalIntegral.integral_of_le pt,← integral_Icc_eq_integral_Ioc,
    ← integral_congr_ae e,integral_integral_swap i]
  refine (integral_prod _ i.integral_prod_right).trans ?_
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le pt,← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono
    (fun _ a => clip_right G a w))

end Triangle

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
