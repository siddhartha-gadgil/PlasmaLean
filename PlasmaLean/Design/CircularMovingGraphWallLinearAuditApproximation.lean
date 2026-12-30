/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditProbe

/-! # Zero-trace fields admit bounded interior approximations -/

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
namespace WallLinear
open WallClose

namespace Audit

namespace Mollify

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space} {t : ℝ}
  {X R : ShellL2 D} {w : L2box D ℝ}

open Metric
variable {G : Space → ℝ} {L : ℝ}
variable {M C : ℝ} {x y : Space}
variable {A : Space → Space}

theorem small_scales (cp : IsCompact (closure D)) (c : Collar D B d) :
    ∃ (V : Space → Space) (t : ℕ → ℝ), ContDiff ℝ 1 V ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ n, 0 < t n ∧ Centered D V (t n) := by
  obtain ⟨V,r,h⟩ := c.cone cp
  obtain ⟨z,hz⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  have p : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨N,a⟩ := eventually_atTop.1 (hz.eventually (p.and h))
  exact ⟨V,fun n => z (n + N),r,
    (tendsto_add_atTop_iff_nat N).mpr (tendsto_nhdsWithin_iff.mp hz).1,
    fun n => a _ (Nat.le_add_left N n)⟩

theorem probe_limit (s : WallPath.Side D B) (r : ContDiff ℝ 1 V)
    {z : ℕ → ℝ} (e : Tendsto z atTop (𝓝 0)) (a : ∀ n, 0 < z n ∧ Centered D V (z n))
    (X : ShellL2 D) (c : ContDiff ℝ 1 A) :
    Tendsto (fun n => ∫ x in D, ⟪motion V (z n) X x,A x⟫) atTop
      (𝓝 (∫ x in D, ⟪X x,A x⟫)) := by
  obtain ⟨C,b⟩ := rate s r X c
  have h : Tendsto (fun n => C * z n) atTop (𝓝 0) := by simpa using e.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun n => b _ (a n).1 (a n).2)

end Mollify

open Mollify

/-- Interior smoothing at zero trace without a priori extension of the physical field. -/
theorem local_approximation {D : Set Space} {B : Space → Space} {d : Space → ℝ}
    (s : WallPath.Side D B) (c : Collar D B d)
    (ae : ∀ᵐ y ∂volume.restrict D, y ∈ interior D) :
    ApproximatesZero D B := by
  obtain ⟨V,t,r,e,a⟩ := small_scales s.cp c
  intro X h
  obtain ⟨w,R,g⟩ := transport s c ae h
  obtain ⟨K,b⟩ := Mollify.budget s r (show Tests B X R w from g)
  refine ⟨fun n => motion V (t n) X,K,?_,fun _ q => probe_limit s r e a X q⟩
  intro n
  exact ⟨motion_smooth s.cp r (a n).1 X,motion_support s.cp r (a n).1 (a n).2 X,
    b _ (a n).1⟩

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
