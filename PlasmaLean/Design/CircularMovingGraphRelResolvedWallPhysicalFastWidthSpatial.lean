/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthCap

/-! # The matched launch subject to the actual pointwise sign condition -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

/-- Calibration at the original uniform sufficient tolerance. Only the pressure
and stress need to meet it to use the sharper current criterion. -/
structure Calibration (m : Mixture) (q η Rₘ C : ℝ) : Prop where
  charge : 0 < q
  tol : 0 < η
  small : η ≤ 1/2
  radius : 0 < Rₘ
  cap : 0 < C
  packets : ∃ H, m.Envelopes Rₘ H
  uniform : ∀ l ∈ Ioc (0:ℝ) 1, ∀ P : ℝ, 0 ≤ P →
    ∀ (j : Space) (s : Space →ₗ[ℝ] Space),
    (∀ X, |⟪s X,X⟫| ≤ η * P * ‖X‖^2) → l*‖j‖ ≤ η*P →
      m.Physical q l P Rₘ C j s ∧ m.Solves q l P Rₘ j s

theorem calibration (m : Mixture) (hq : 0 < q) : ∃ η Rₘ C, Calibration m q η Rₘ C := by
  obtain ⟨Rₘ,C,r,c,e⟩ := m.envelopes
  obtain ⟨u,_,d,y⟩ := m.total_bounds
  obtain ⟨η,p,z,h⟩ := m.uniform hq r.le
  refine ⟨η,Rₘ,3*C/u,hq,p,z,r,by positivity,⟨C,e⟩,?_⟩
  intro l hl P hp j s b a
  have t := h _ hl _ hp _ _ b a
  exact ⟨m.physical hl.1 c.le e t
    (m.phase_bound hl.1 hp c.le d (y l ⟨hl.1.le,hl.2⟩).1 z b),t⟩

theorem Calibration.prepare (c : Calibration (calibrated z) q η Rₘ C)
    (hl : l ∈ Ioc (0:ℝ) 1) (hp : 0 ≤ P) (s : Space →ₗ[ℝ] Space)
    (b : ∀ X, |⟪s X,X⟫| ≤ η * P * ‖X‖^2)
    (pos : ∀ p, 0 ≤ ((calibrated z).profile q l P j s).val p) :
    ∃ g : Species.Seed (charges q), Prepared z q l P Rₘ (2*C) j s g := by
  have h := (c.uniform l hl P hp 0 s b (by simpa using mul_nonneg c.tol.le hp)).1
  have p := physical _ s c.charge hl.1
    ((div_nonneg hp zero_le_two).trans (Moments.positive_pressure hp c.small b)) h pos
  have cc := mul_pos zero_lt_two c.cap
  have m := p.good hl.1 hp cc.le
  refine ⟨p.seed hl.1 hp cc.le,rfl,p,m.weighted z p.moments,fun y => (m.range y).2,?_⟩
  intro y hy
  exact mem_closedBall_zero_iff.mp ((m.all y.1).support (subset_tsupport _ hy))

theorem Calibration.launch (c₀ : Calibration (calibrated z) q η Rₘ C)
    {Ω : Set Space} {d : Data} {η' : ℝ} (h : Matched.Regular Ω d) (e : Admissible η' K d)
    (b : ∀ x X, |⟪d.stress x X,X⟫| ≤ η * d.pressure x * ‖X‖^2)
    (pos : ∀ p, 0 ≤ Matched.launch z q d p) :
    Nonempty (SpatialLaunch z q Rₘ (2*C) K Ω d) := by
  have k := c₀.radius
  have c := mul_pos zero_lt_two c₀.cap
  choose g hg using fun x => c₀.prepare (j:=d.current x) (e.scale x)
    (e.pressure x) (d.stress x) (b x) (fun y => pos (x,y))
  have eq : ∀ y : Flight.Species.Phase, Matched.launch z q d y = (g y.1).val y.2 :=
    fun y => congrFun (hg y.1).profile.symm _
  have s : ∀ y, Matched.launch z q d y ≠ 0 → y.1 ∈ Ω ∧ ‖y.2.2‖ ≤ Rₘ := by
    intro y hy
    constructor
    · exact by_contra fun b => hy ((smooth_launch z q h e y.2.1).zero (y.1,y.2.2)
        fun t => b t.1)
    rw [eq] at hy
    exact ((hg y.1).radius y.2 hy).trans
      (mul_le_of_le_one_left k.le (e.scale y.1).2)
  have m : HasCompactSupport (Matched.launch z q d) := by
    refine HasCompactSupport.intro
      (h.compact.prod (isCompact_univ.prod (isCompact_closedBall 0 Rₘ))) ?_
    intro y hy
    exact by_contra fun b => hy ⟨subset_closure (s y b).1,mem_univ _,
      mem_closedBall_zero_iff.mpr (s y b).2⟩
  have l : Integrable (Matched.launch z q d) Flight.Species.ν :=
    (continuous_launch z q h e).integrable_of_hasCompactSupport m
  refine ⟨g,hg,smooth_launch z q h e,s,?_,m,l.toL1 _,l.coeFn_toL1,
    observables z (Eventually.of_forall hg) _ (l.coeFn_toL1.trans (Eventually.of_forall eq))⟩
  intro y
  rw [eq]
  exact ⟨(g y.1).nonneg _, ((hg y.1).cap y.2).trans (mul_le_mul_of_nonneg_left (e.cap y.1) c.le)⟩

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
