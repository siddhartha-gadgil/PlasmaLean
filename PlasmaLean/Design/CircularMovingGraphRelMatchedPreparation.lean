/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedElectric

/-! # One relative margin for the calibrated six-species preparation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)
variable {q l P Rₘ C : ℝ} {J : Space} {S : Space →ₗ[ℝ] Space} {f : Densities}

/-- All pointwise launch conditions use the same six-species seed, with
the Maxwell velocity weight from the kinetic evolution. -/
structure Prepared (q l P Rₘ C : ℝ) (J : Space) (S : Space →ₗ[ℝ] Space)
    (g : Flight.Species.Seed (charges q)) : Prop where
  profile : g.val = ((calibrated z).profile q l P J S).val
  physical : (calibrated z).Physical q l P Rₘ C J S
  current : (∫ y, g.val y • Flight.Species.weight masses (charges q) y
    ∂Flight.Species.μ) = electric J
  cap : ∀ y, g.val y ≤ C * (P/l^5)
  radius : ∀ y, g.val y ≠ 0 → ‖y.2‖ ≤ l * Rₘ

theorem calibrated_tolerance (hq : 0 < q) :
    ∃ η Rₘ C : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 0 < Rₘ ∧ 0 < C ∧
      ∀ l ∈ Ioc (0:ℝ) 1, ∀ P : ℝ, 0 ≤ P →
      ∀ (J : Space) (S : Space →ₗ[ℝ] Space),
        (∀ X, |⟪S X,X⟫| ≤ η * P * ‖X‖^2) → l*‖J‖ ≤ η*P →
        ∃ g : Flight.Species.Seed (charges q), Prepared z q l P Rₘ C J S g := by
  obtain ⟨η,Rₘ,C,i,j,k,c,e⟩ := (calibrated z).one_tolerance hq
  refine ⟨η,Rₘ,C,i,j,k,c,?_⟩
  intro l hl P hp J S b d
  have h := e l hl P hp J S b d
  have m := h.good hl.1 hp c.le
  refine ⟨h.seed hl.1 hp c.le,rfl,h,m.weighted z h.moments,
    fun y => (m.range y).2,?_⟩
  intro y hy
  exact mem_closedBall_zero_iff.mp ((m.all y.1).support (subset_tsupport _ hy))

theorem Prepared.agreement {d : ℝ} {g : Flight.Species.Seed (charges q)}
    (h : Prepared z q 1 (32*d) Rₘ C 0 0 g) :
    g.val = distribution z d :=
  h.profile.trans (unmodulated z q d)

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
