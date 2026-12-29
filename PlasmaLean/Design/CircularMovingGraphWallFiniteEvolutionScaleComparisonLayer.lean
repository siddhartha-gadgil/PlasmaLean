/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonNormalized

/-! # Uniform layer estimates for the entire ten-second interval -/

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
namespace Comparison

open Bath.Burn Bath.Burn.Rel Rel.Mild
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Flight Flight.Species
open Pulse Cuts PhaseData
open Spatial Stress MeteredRun
open scoped NNReal

variable {τ b c perm ξ η k L T Λ t : ℝ} {w : Device τ b} {D : Set Space}
    {P : ℝ → Space ≃ₜ Space} {C δ ρ σ ε : ℝ}

namespace Bulk

variable {M R : ℝ} {B bad : Set Space}

def change (w : Device τ b) (L : ℝ) (P : ℝ → Space ≃ₜ Space) (t : ℝ) : Space → Values :=
  variation w (P (L⁻¹*t)) ∘ Dilation.back L

structure Layer (w : Device τ b) (P : ℝ → Space ≃ₜ Space) (C M L : ℝ)
    (bad : Set Space) : Prop where
  long : 1 ≤ L
  positive : 0 < C
  measurable : MeasurableSet bad
  finite : volume bad ≠ ⊤
  size : volume.real bad ≤ M*L^2
  signal : ∀ t ∈ Icc (0:ℝ) 10, Measurable (change w L P t)
  bound : ∀ t ∈ Icc (0:ℝ) 10, ∀ y, ‖change w L P t y‖ ≤ 2*C
  away : ∀ t ∈ Icc (0:ℝ) 10, ∀ y ∉ bad, ‖change w L P t y‖ ≤ C*10/L

theorem layer (h : Homology.Pulse w ρ σ T ε η k P) (p : 1 ≤ L) (c : 0 < C)
    (j : 10 ≤ L*T) (g : Both w P 0 C)
    (u : ∀ t ∈ Icc (0:ℝ) 10, Both w P (L⁻¹*t) C)
    (r : C*10 ≤ R) (v : Cuts.Tube (Inner w) (Plasma w) B R M L bad) :
    Layer w P C M L bad := by
  have o := zero_lt_one.trans_le p
  have d (t) (ht : t ∈ Icc (0:ℝ) 10) : EqOn (P (L⁻¹*t)) id (Plasma w)ᶜ :=
    h.outside _ ⟨mul_nonneg (inv_nonneg.mpr o.le) ht.1,
      (inv_mul_le_iff₀ o).mpr (ht.2.trans j)⟩
  refine ⟨p,c,v.measurable,v.finite,v.size,?_,?_,?_⟩
  · intro t ht
    have s : ContDiff ℝ 2 (fun z : ℝ × Space => P z.1 z.2) := h.solution.motion.inner
    have q : ContDiff ℝ 1 (P (L⁻¹*t)) :=
      (s.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
    exact (measured_variation w q (d t ht)).comp (by unfold Dilation.back; fun_prop)
  · exact fun t ht y => (u t ht).variation_bound c.le g h.solution.launch.1
      (d t ht) (Dilation.back L y)
  exact fun t ht y hy => (u t ht).away o c.le ht (d t ht) r (mt (@v.inner y) hy)

theorem Layer.square (h : Layer w P C M L bad) (ht : t ∈ Icc (0:ℝ) 10) :
    SquareBound (Dilation.back L ⁻¹' w.W) L ((2*C)^2*M + (C*10)^2*volume.real w.W)
      (change w L P t) :=
  split_normalized h.long w.wall.wall.op.measurableSet w.wall.wall.cp
    h.measurable h.finite h.size (h.signal t ht).aestronglyMeasurable
    (ae_of_all _ (h.bound t ht)) (ae_of_all _ (h.away t ht))

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
