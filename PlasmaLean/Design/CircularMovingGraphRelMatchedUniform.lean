/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedScale

/-! # A single tolerance with actual physical densities for the whole cold tail -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species

variable {q Rₘ l P : ℝ} {J : Space} {S : Space →ₗ[ℝ] Space}

namespace Mixture

variable (a : Mixture)

/-- Exact four moment identities and three nonnegative compactly supported
densities. The global phase cap only requires a bound for P/l⁵. -/
structure Physical (q l P Rₘ C : ℝ) (J : Space) (S : Space →ₗ[ℝ] Space) : Prop where
  moments : Exact a q (a.number l P S) P J S (a.profile q l P J S)
  D : Envelope (l*Rₘ) (C * (P/l^5)) (a.profile q l P J S).D
  T : Envelope (l*Rₘ) (C * (P/l^5)) (a.profile q l P J S).T
  E : Envelope (l*Rₘ) (C * (P/l^5)) (a.profile q l P J S).E

theorem physical {C C' : ℝ} (hl : 0 < l) (c : 0 ≤ C) (e : a.Envelopes Rₘ C)
    (h : a.Solves q l P Rₘ J S)
    (b : C * (3 * a.number l P S / 2) / l^3 ≤ C' * (P / l^5)) :
    a.Physical q l P Rₘ C' J S := by
  have j : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have i : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  unfold Solves at h
  exact ⟨a.exact_profile hl h,
    (a.D.modulate e.D c hl j h.nonnegative (fun _ t => (h.range _ t).1)).mono le_rfl b,
    (a.T.modulate e.T c hl j h.nonnegative (fun _ t => (h.range _ t).2.2)).mono le_rfl b,
    (a.E.modulate e.E c hl i h.nonnegative (fun _ t => (h.range _ t).2.1)).mono le_rfl b⟩

/-- The tolerance, support radius and phase coefficient are selected
before the pressure, stress, current and local momentum scale. -/
theorem one_tolerance (hq : 0 < q) :
    ∃ η Rₘ C : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 0 < Rₘ ∧ 0 < C ∧
      ∀ l ∈ Ioc (0:ℝ) 1, ∀ P : ℝ, 0 ≤ P →
      ∀ (J : Space) (S : Space →ₗ[ℝ] Space),
        (∀ X, |⟪S X,X⟫| ≤ η * P * ‖X‖^2) → l*‖J‖ ≤ η*P →
        a.Physical q l P Rₘ C J S := by
  obtain ⟨Rₘ,C,r,c,e⟩ := a.envelopes
  obtain ⟨m,_,d,y⟩ := a.total_bounds
  obtain ⟨η,p,z,h⟩ := a.uniform hq r.le
  refine ⟨η,Rₘ,3*C/m,p,z,r,by positivity,?_⟩
  intro l hl P hp J S b j
  exact a.physical hl.1 c.le e (h _ hl _ hp _ _ b j)
    (a.phase_bound hl.1 hp c.le d (y l ⟨hl.1.le,hl.2⟩).1 z b)

end Mixture

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
