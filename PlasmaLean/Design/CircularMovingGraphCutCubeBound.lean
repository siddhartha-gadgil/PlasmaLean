/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutCubeSum

/-! # Measuring the thermal inventory from the uncentered density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

namespace Cube
open Bath.Burn.Retain
open scoped NNReal

namespace Correction

variable {ι : Type*} {W E bad A O : Set Space} {u : Correction ι} {V N t : ℝ}

/-- The raw distribution has bounded number density. Any measuring cube
meeting the region outside the exceptional set has zero mean. -/
structure Controlled (u : Correction ι) (W bad : Set Space) (V N : ℝ) : Prop
    extends Valid u W V where
  nonneg : 0 ≤ N
  four : Four u
  cap : ∀ i ∈ u.k, ∀ t ∈ I, ∀ᵐ x ∂volume.restrict W, (u.c i).ρ t x ≤ N
  still : ∀ t ∈ I, ∀ x ∉ bad, ∀ i ∈ u.k, x ∈ (u.c i).F →
    ∀ᵐ y ∂volume.restrict (u.c i).F, (u.c i).J t y = 0

theorem Controlled.max_ae (h : u.Controlled W bad V N) (ht : t ∈ I) :
    ∀ᵐ x ∂volume.restrict W, ‖u.directed t x‖ ≤ 12*N*V^2 := by
  have z : ∀ᵐ x ∂volume.restrict W, ∀ i ∈ (u.k : Set ι),
      (u.c i).ρ t x ∈ Icc (0:ℝ) N ∧ ‖(u.c i).J t x‖ ≤ (u.c i).ρ t x * V := by
    rw [ae_ball_iff (Finset.countable_toSet u.k)]
    intro i hi
    filter_upwards [h.cap i hi t ht,(h.cells i hi).moments.limit t ht] with x b c
    exact ⟨⟨c.1,b⟩,c.2⟩
  exact z.mono fun _ v => h.maximum h.four ht h.nonneg (fun i hi _ => v i hi)

theorem Controlled.correct (h : u.Controlled W bad V N) (ht : t ∈ I)
    (sub : E ⊆ W) (me : MeasurableSet E) (mb : MeasurableSet bad)
    {lab : ℝ → Space → ℝ} {a b M D : ℝ} (s : D+12*N*V^2 ≤ M)
    (p : CellDensity A O E bad a b D (fun x => lab t x - u.X t x)) :
    CellDensity A O E bad a b M (u.thermal lab t) := by
  have pn := h.nonneg
  have l : D ≤ M := (le_add_of_nonneg_right (by positivity)).trans s
  refine ⟨p.meas.sub (h.measurable ht),?_,p.first.trans l,p.second.trans l,?_⟩
  · filter_upwards [p.bound,(h.max_ae ht).filter_mono
      (ae_mono (Measure.restrict_mono sub le_rfl))] with x hx bx
    exact (norm_sub_le _ _).trans ((add_le_add hx bx).trans s)
  filter_upwards [p.match_off,ae_restrict_mem (me.diff mb)] with x hx dx
  rw [thermal,quiet (h.still t ht x dx.2),sub_zero]
  exact hx

end Correction

end Cube
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
