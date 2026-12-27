/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLaunchZone
public import PlasmaLean.Design.CircularMovingGraphRelLocalCell

/-! # Smooth compact radial packets representing homogeneous measure trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal
open Rel.Kernel Rel.Kernel.Local

namespace Column

/-- A single globally C¹ compact extension of the radial density.
Its measure identity and sign are imposed only during the pulse. -/
structure PacketPath (T : ℝ) (μ : ℝ → Measure Space) where
  f : ℝ → Space → ℝ
  smooth : ContDiff ℝ 1 (Function.uncurry f)
  compact : HasCompactSupport (Function.uncurry f)
  radial : ∀ t x y, ‖x‖ = ‖y‖ → f t x = f t y
  nonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ f t x
  eval : ∀ t ∈ Icc 0 T, ∀ g : Space → ℝ, Measurable g →
    (∫ x, f t x * g x) = ∫ x, g x ∂μ t

namespace PacketPath

variable {T t : ℝ} {μ : ℝ → Measure Space} (p : PacketPath T μ)

theorem smooth_at (t : ℝ) : ContDiff ℝ 1 (p.f t) :=
  p.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem compact_at (t : ℝ) : HasCompactSupport (p.f t) := by
  apply HasCompactSupport.intro (p.compact.isCompact.image continuous_snd)
  intro x h
  exact not_ne_iff.mp fun v => h ⟨(t,x),subset_tsupport _ v,rfl⟩

def packet (h : t ∈ Icc 0 T) : Species.Packet (μ t) :=
  ⟨p.f t,(p.smooth_at t).continuous,p.compact_at t,p.nonneg t h,p.eval t h⟩

theorem population (h : t ∈ Icc 0 T) : Kernel.Local.Population volume (p.f t) :=
  ⟨(p.smooth_at t).continuous.measurable,ae_of_all _ (p.nonneg t h),
    (p.smooth_at t).continuous.integrable_of_hasCompactSupport (p.compact_at t)⟩

end PacketPath

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
