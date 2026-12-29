/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologySolenoidal

/-! # The physical equations in the open shell layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {x y : Space} {k t T τ L C : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}
    {I : Set ℝ} {Z : ℝ → ℝ → Profile MHD.Index}

theorem recover_layer (gas : MHD.Gas μ p ρ γ)
    (h : ContDiff ℝ ∞ φ) (ks : HasCompactSupport φ) (e : ∀ x ∈ Drift.buffer φ, χ x = 1)
    (s : Side Ω B) (inc : Drift.buffer φ ⊆ Ω)
    (sol : Solves (MHD.matrix μ p ρ γ χ) (data χ φ k B) T u)
    (d : τ ∈ Ioo 0 T) (f : Edges φ k Ω B u (Icc (-τ) τ)) :
    Layer φ k (Icc (-τ) τ) B μ p ρ γ (MHD.N u) (MHD.U u) (MHD.G u) ∧
      EqOn (MHD.U u 0) (ramp φ k) (Drift.band φ (1/8) (7/8)) := by
  let W := Drift.band φ (1/8) (7/8)
  let I := Icc (-τ) τ
  have l (t) (ht : t ∈ I) : |t| < T := (abs_le.mpr ht).trans_lt d.2
  have g (t) (ht : t ∈ I) (x : Space) := sol.smooth _ (l t ht) x
  have a (t) (ht : t ∈ I) (x : Space) := Cone.actual sol (l t ht) x
  have m (x) (hx : x ∈ W) := e x (Drift.in_buffer hx)
  have init (x) (hx : x ∈ W) : u 0 x = MHD.pack 1 (ramp φ k x) (B x) := by
    rw [sol.initial,data_eq (m _ hx)]
  have zero : EqOn (MHD.G u 0) B W := by
    intro x hx
    rw [MHD.G,init _ hx]
    rfl
  have g₀ (x : Space) (hx : x ∈ W) : fieldDiv (MHD.G u 0) x = 0 := by
    rw [fieldDiv,(zero.eventuallyEq_of_mem ((Drift.band_open h _ _).mem_nhds hx)).fderiv_eq]
    exact s.div _ (inc (Drift.in_buffer hx))
  have law (t) (ht : t ∈ I) (x : Space) (hx : x ∈ W) :=
    MHD.induction gas (m _ hx) (g _ ht x) (a _ ht x)
  refine ⟨⟨?_,fun t ht x _ => MHD.smooth_U (g _ ht x),?_,?_,f.positive⟩,?_⟩
  · refine ⟨fun x hx => ⟨?_,zero hx⟩,fun t ht x _ =>
      (MHD.smooth_N (g _ ht x)).differentiableAt (by norm_num),fun t ht x _ =>
      (MHD.smooth_U (g _ ht x)).differentiableAt (by norm_num),fun t ht x _ =>
      (MHD.smooth_G (g _ ht x)).differentiableAt (by norm_num),?_,?_,?_,
      fun t ht x hx => MHD.mass gas (m _ hx) (g _ ht x) (a _ ht x) (f.range _ ht _ hx),law,
      fun t ht x hx => MHD.momentum gas (m _ hx) (g _ ht x) (a _ ht x) (f.range _ ht _ hx)⟩
    · rw [MHD.N,init _ hx,MHD.number_pack]
    · intro t ht x hx
      have y : ContDiffAt ℝ 1 (MHD.N u t) x :=
        ((MHD.smooth_N (g _ ht x)).of_le (by norm_num)).comp x
          (contDiffAt_const.prodMk contDiffAt_id)
      have n : 0 < MHD.N u t x := by
        rw [MHD.N,← MHD.clip_eq (f.range _ ht _ hx)]
        exact MHD.clip_pos _
      exact (contDiffAt_const.mul (y.rpow contDiffAt_const n.ne')).contDiffWithinAt
    · intro t ht x _
      exact (((MHD.smooth_G (g _ ht x)).of_le (by norm_num)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    exact fun _ ht _ hx => f.solenoidal h ks s (convex_Icc _ _) isCompact_Icc
      ⟨neg_nonpos.mpr d.1.le,d.1.le⟩ (fun _ r _ _ => g _ r _) law g₀ ht hx
  · intro t ht x hx
    rw [MHD.U,(f.low _ ht _ hx).1,state_static]
    rfl
  · intro t ht x hx
    rw [MHD.U,(f.high _ ht _ hx).1]
    rfl
  intro x hx
  rw [MHD.U,init _ hx]
  rfl

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
