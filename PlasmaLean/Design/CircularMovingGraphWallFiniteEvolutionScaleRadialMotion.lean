/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleRadialData

/-! # The strictly changing core volume on the enlarged device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Scale

open Stress Homology

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε η a S T L e t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space}

variable {k : ℝ}

theorem radial (h : Homology.Pulse w ρ σ T (ε/L^3) (η/(1+L)) k P) (pη : 0 < η) :
    RadialPulse w L ρ σ (L*T) ε η (k/L) (path pl P) := by
  have m := pulse_time pl T
  have p := pow_pos pl 3
  have d := w.v.dom.oi.measurableSet
  refine ⟨pl,div_ne_zero h.active pl.ne',solution pl w.wall.wall.op.measurableSet m h.solution,
    ⟨_,mul_pos p h.energy.1,?_⟩,regular_pulse pl h.open_regular,
    fun _ ht => radial_transform w pl (h.magnetic _ (m ht)),?_,
    fun _ ht _ hx => radial_state w pl h ht hx,?_,?_,?_,rest_radial w pl h pη⟩
  · intro t ht
    have z := h.energy.2 _ (m ht)
    rw [show Drift.paths (path pl P) = paths pl (Drift.paths P) from rfl,energy_eq]
    exact ⟨mul_le_mul_of_nonneg_left z.1 p.le,(lt_div_iff₀' p).mp z.2⟩
  · intro t ht
    rw [← radial_time]
    exact h.scale _ (m ht)
  · intro t ht x hx
    rw [path_apply,h.outside _ (m ht) (show Dilation.back L x ∈ (core w.v.S w.v.w)ᶜ from hx),
      id_eq,id_eq,Dilation.back,smul_inv_smul₀ pl.ne']
  · intro t ht
    rw [path_image,volume_scale pl (region_measurable _ d),volume_scale pl d,h.volume_eq _ (m ht),
      radial_time,mul_left_comm]
  intro t ht s hs ne
  rw [path_image,path_image,volume_scale pl (region_measurable _ d),
    volume_scale pl (region_measurable _ d)]
  exact fun q => h.distinct _ (m ht) _ (m hs)
    (fun w => ne (mul_left_cancel₀ (inv_pos.mpr pl).ne' w)) (mul_left_cancel₀ p.ne' q)

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
