/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakFiber

/-! # A single space-time majorant for shifted observations -/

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

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}


def phaseShift (g : Total) (y x : Space) :=
  ∫ z, |g (x+y,z)-g (x,z)| ∂Species.μ

/-- The field and phase translation errors and the two high-momentum
tails need to be small only in bulk. -/
structure Compared (A : ℝ) (D H : Flight.Field) (y : Space) (s : ℝ) (g : Total)
    (R : Space → ℝ) : Prop where
  phase : ∀ᵐ x, phaseShift g y x ≤ R x
  field : ∀ᵐ x, fieldShift D H y s x ≤ R x
  high : ∀ᵐ x, mass A g x ≤ R x
  moved : ∀ᵐ x, mass A g (x+y) ≤ R x

structure Control (F : Space × ℝ → ℝ) (X : ℝ) : Prop where
  meas : Measurable F
  bound : ∀ z, F z ∈ Icc 0 X

def sensor (K : Space → ℝ) (F : Space × ℝ → ℝ) (a : Space) (s : ℝ) :=
  ∫ x, |K (x-a)| * F (x,s)

theorem Control.int (m : Control F X) (j : Integrable K) (a : Space) (s : ℝ) :
    Integrable (fun x => |K (x-a)| * F (x,s)) := by
  have b := j.abs.comp_sub_right a
  refine (b.mul_const X).mono' (b.aestronglyMeasurable.mul
    (m.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,Real.norm_of_nonneg (abs_nonneg _),Real.norm_of_nonneg (m.bound _).1]
  exact mul_le_mul_of_nonneg_left (m.bound _).2 (abs_nonneg _)

theorem Control.positive (m : Control F X) (K : Space → ℝ) (a : Space) (s : ℝ) :
    0 ≤ sensor K F a s :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (m.bound _).1

theorem Control.probes (m : Control F X)
    (h : Compared A D H y s g (fun x => F (x,s)))
    (ck : Continuous K) (hk : HasCompactSupport K)
    {K' : Space → ℝ} (ck' : Continuous K') (hk' : HasCompactSupport K')
    (eq : ∀ z, K' (z+y) = K z) (a : Space) :
    probe A g K a ≤ sensor K F a s ∧ probe A g K' a ≤ sensor K F a s := by
  have i := m.int (ck.integrable_of_hasCompactSupport hk) a s
  constructor
  · apply integral_mono_ae (probe_int ck hk A g a) i
    filter_upwards [h.high] with x hx
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  rw [Tail.probe,← integral_add_right_eq_self _ y]
  apply integral_mono_ae ((measurePreserving_add_right volume y).integrable_comp_of_integrable
    (probe_int ck' hk' A g a)) i
  filter_upwards [h.moved] with x hx
  change |K' (x+y-a)| * mass A g (x+y) ≤ _
  rw [show x+y-a = x-a+y by abel,eq]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
