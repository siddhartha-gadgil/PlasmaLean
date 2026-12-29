/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftMagneticGap

/-! # A thin separating cutoff chosen before the direction of motion -/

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

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

variable {h β : ℝ}

/-- The magnetic scale is set by the trace inequality, the length
scale by the cutoff and uniform continuity in the closed shell. -/
structure Collar (φ : Space → ℝ) (D E : Set Space) (B : Space → Space) (h β : ℝ)
    : Prop extends Cut φ D E where
  pos : 0 < h
  field : 0 < β
  support : tsupport φ ⊆ thickening h (closure D)
  touch : Supports D E B β
  close : ∀ x ∈ E \ D, ∀ y ∈ E \ D, dist x y < h → dist (B x) (B y) < β/2

theorem exists_collar (k : IsCompact (closure D)) (o : IsOpen E) (s : closure D ⊆ E)
    (a : Side (E \ D) B) (p : 0 < β) (e : Supports D E B β) {L : ℝ} (l : 0 < L) :
    ∃ h ∈ Ioc 0 L, ∃ φ, Collar φ D E B h β := by
  obtain ⟨δ,j,m⟩ := Metric.uniformContinuousOn_iff.mp
    (a.cp.uniformContinuousOn_of_continuous a.cont) _ (half_pos p)
  have q := lt_min j l
  obtain ⟨φ,d⟩ := exists_cut k (o.inter isOpen_thickening)
    (subset_inter s (self_subset_thickening q _))
  refine ⟨_,⟨q,min_le_right _ _⟩,φ,⟨d.smooth,d.compact,d.core,
    d.shell.trans inter_subset_left⟩,q,p,d.shell.trans inter_subset_right,e,?_⟩
  exact fun x hx y hy w => m x (subset_closure hx) y (subset_closure hy) (lt_min_iff.mp w).1

theorem Collar.ray (a : Collar φ D E B h β) (hc : c ≠ 0) :
    ∃ y ∈ E \ closure D, Transverse c (B y) (β/2) ∧
      fieldDiv (ramp φ c) y = -(‖c‖/h) := by
  obtain ⟨x,hx,m,r,z,w⟩ := a.touch c hc
  have d := a.toCut
  have b := fraction_zero (φ := φ) (fun j => far r hc a.pos (a.support j))
  have p := norm_pos_iff.mpr hc
  have q := div_pos a.pos p
  let f := fun t : ℝ => fraction φ (x + t • c)
  let g := fun t : ℝ => fieldDiv (ramp φ c) (x + t • c)
  have l : ∀ t, HasDerivAt f (g t) t := d.line _ _
  have k : Continuous f := continuous_iff_continuousAt.mpr fun t => (l t).continuousAt
  obtain ⟨t,j,u⟩ := exists_hasDerivAt_eq_slope f g q k.continuousOn (fun u _ => l u)
  have zero : f 0 = 1 := by simpa [f] using d.fraction_one hx
  rw [zero,show f _ = 0 from b,sub_zero,zero_sub,neg_div,one_div,inv_div] at u
  have v := (d.where_div (show g t ≠ 0 from u.trans_ne (neg_ne_zero.mpr
    (div_pos p a.pos).ne'))).1
  refine ⟨_,v,transverse_close z w (a.close x m _ ⟨v.1,fun i => v.2 (subset_closure i)⟩ ?_),u⟩
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos j.1]
  exact (lt_div_iff₀ p).mp j.2

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
