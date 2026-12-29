/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftSolenoidal

/-! # A smooth ideal layer joining a rigid translation to rest -/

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

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {c x : Space} {t T τ : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}

theorem recover_layer (gas : MHD.Gas μ p ρ γ)
    (h : ContDiff ℝ ∞ φ) (ks : HasCompactSupport φ) (e : ∀ x ∈ buffer φ, χ x = 1)
    (o : IsOpen Ω) (s : Side Ω B) (inc : buffer φ ⊆ Ω)
    (sol : Solves (MHD.matrix μ p ρ γ χ) (data χ φ c B) T u)
    (d : τ ∈ Ioo 0 T) (f : Edges φ c Ω B u (Icc (-τ) τ)) :
    Layer φ c (Icc (-τ) τ) B μ p ρ γ (MHD.N u) (MHD.U u) (MHD.G u) ∧
      EqOn (MHD.U u 0) (ramp φ c) (band φ (1/8) (7/8)) := by
  let W := band φ (1/8) (7/8)
  let I := Icc (-τ) τ
  have l (t) (ht : t ∈ I) : |t| < T := (abs_le.mpr ht).trans_lt d.2
  have g (t) (ht : t ∈ I) (x : Space) := sol.smooth _ (l t ht) x
  have a (t) (ht : t ∈ I) (x : Space) := Cone.actual sol (l t ht) x
  have m (x) (hx : x ∈ W) := e x (in_buffer hx)
  have init (x) (hx : x ∈ W) : u 0 x = MHD.pack 1 (ramp φ c x) (B x) := by
    rw [sol.initial,data_eq (m _ hx)]
  have zero : EqOn (MHD.G u 0) B W := by
    intro x hx
    rw [MHD.G,init _ hx]
    rfl
  have g₀ (x : Space) (hx : x ∈ W) : fieldDiv (MHD.G u 0) x = 0 := by
    rw [fieldDiv,(zero.eventuallyEq_of_mem ((band_open h _ _).mem_nhds hx)).fderiv_eq]
    exact s.div _ (inc (in_buffer hx))
  have law (t) (ht : t ∈ I) (x : Space) (hx : x ∈ W) :=
    MHD.induction gas (m _ hx) (g _ ht x) (a _ ht x)
  refine ⟨⟨?_,fun t ht x _ => MHD.smooth_U (g _ ht x),?_,?_⟩,?_⟩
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
    exact fun _ ht _ hx => f.solenoidal h ks o s (convex_Icc _ _) isCompact_Icc
      ⟨neg_nonpos.mpr d.1.le,d.1.le⟩ (fun _ r _ _ => g _ r _) law g₀ ht hx
  · intro t ht x hx
    rw [MHD.U,(f.low _ ht _ hx).1]
    rfl
  · intro t ht x hx
    rw [MHD.U,(f.high _ ht _ hx).1]
    rfl
  intro x hx
  rw [MHD.U,init _ hx]
  rfl

/-- For every translation speed, the transition region has a classical
solution of the physical equations, for a common positive interval on
both sides of launch. Its initial speed nowhere exceeds the prescribed
one. This uses only the original field on the plasma side. -/
theorem layer (c : Space) (gas : MHD.Gas μ p ρ γ) (hφ : ContDiff ℝ ∞ φ)
    (ks : HasCompactSupport φ) (o : IsOpen Ω) (s : Side Ω B)
    (inc : {x | φ x ∈ Icc (1/10) (9/10)} ⊆ Ω) :
    ∃ T > (0:ℝ), ∃ N U G, Layer φ c (Icc (-T) T) B μ p ρ γ N U G ∧
      (∀ x ∈ band φ (1/8) (7/8), ‖U 0 x‖ ≤ ‖c‖) ∧
      (∀ x ∈ band φ (1/8) (7/8), U 0 x = Real.smoothTransition (3*φ x-1) • c) := by
  have k : IsCompact (buffer φ) := band_compact hφ ks (by norm_num) _
  obtain ⟨χ,a,b,m,j⟩ := cutoff_exists k o inc
  have e (x) (hx : x ∈ buffer φ) : χ x = 1 := (j x hx).eq_of_nhds
  have compact : HasCompactSupport (data χ φ c B) := b.smul_right
  obtain ⟨T,pT,u,sol⟩ := Hyperbolic.solve (MHD.matrix_symm gas a b)
    (data_smooth hφ o s a m c) compact
  obtain ⟨τ,d,f⟩ := edges gas a b hφ ks e o s inc pT sol
  obtain ⟨r,z⟩ := recover_layer gas hφ ks e o s inc sol d f
  refine ⟨τ,d.1,_,_,_,r,?_,fun _ hx => z hx⟩
  intro x hx
  rw [z hx]
  exact ramp_norm _ _ _

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
