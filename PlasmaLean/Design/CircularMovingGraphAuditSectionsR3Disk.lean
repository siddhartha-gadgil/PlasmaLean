/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Wide
public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Jordan

/-! # Return on the entire disk of every sufficiently small invariant graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace SectionAudit
open Metric

variable {p : Poly} {F : Flow p (2*π)} {A B τ s : ℝ}
  {e : OpenPartialHomeomorph Plane Plane} {E : Plane → Plane}

/-- A launch for which azimuth is a valid increasing time parameter for
the whole turn. The analytic flow is available locally about the launch. -/
def Returns (F : Flow p (2*π)) (z : Plane) : Prop :=
  z ∈ F.LaunchDomain ∧ AnalyticAt ℝ F.returnMap z ∧ F.u z 0 = z ∧
    ∀ t ∈ Icc (0:ℝ) (2*π),
      HasDerivAt (F.u z) (speed p t (F.u z t)) t ∧ 0 < 1+(F.u z t).1 ∧
      1/2 < angular t (target p (position t (F.u z t).1 (F.u z t).2))

theorem returns (F : Flow p (2*π)) : ∀ᶠ z in 𝓝 0, Returns F z := by
  filter_upwards [F.solution.eventually_nhds] with y hy
  have m : y ∈ F.LaunchDomain := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hy] with z hz
    refine ⟨hz.1,?_⟩
    intro t ht
    obtain ⟨d,r,a⟩ := hz.2 t ht
    exact ⟨d,Flow.speed_analytic r (lt_trans (by norm_num) a)⟩
  have q := (show ∀ᶠ z in 𝓝 y, _ from hy).self_of_nhds
  exact ⟨m,F.return_analytic y m,q.1,
    fun t ht => q.2 t ⟨(neg_nonpos.mpr two_pi_pos.le).trans ht.1,ht.2⟩⟩

/-- The disk is specified by an ambient homeomorphism with the prescribed
boundary map, so its definition does not depend on a choice of spanning map. -/
def Disk (F : Flow p (2*π)) (Z : ℝ → Plane) : Prop :=
  (∃ g : ℂ ≃ₜ Plane, (∀ t, g (Circle.exp t) = Z t) ∧
    g '' sphere 0 1 = range Z ∧ g '' closedBall 0 1 = TauCeti.filledHull (range Z)) ∧
  0 ∈ interior (TauCeti.filledHull (range Z)) ∧
  ∀ z ∈ TauCeti.filledHull (range Z), Returns F z

theorem Chart.disks {J : ℝ → Plane → Plane} (c : Chart F A B τ e J)
    (a : 0 < A) (b : 0 < B) (ab : A*B = 2) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ r, GoodFrequency τ s r →
      ∀ g : InvariantGraph τ s r (J s), Disk F (coords e A B s ∘ g.X) := by
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (returns F)
  have small := small_graphs a b ab e c.source c.origin (ball_mem_nhds 0 hδ)
  filter_upwards [small,c.ready,self_mem_nhdsWithin] with s m w hs r hf g
  change s ≠ 0 at hs
  let f := fun x => r + g.V (g.H.symm x)
  have fx (t : ℝ) : f (g.H t) = (g.X t).2 := by simp [f,InvariantGraph.X]
  have cf : Continuous f := continuous_const.add (g.bounds.1.2.continuous.comp g.H.symm.continuous)
  have pf : Function.Periodic f (2*π) := by
    intro x
    obtain ⟨t,rfl⟩ := g.H.surjective x
    rw [← g.degree,fx,fx]
    simp [InvariantGraph.X,g.periodic t]
  have bd (x : ℝ) : f x ∈ Icc 1 5 := by
    obtain ⟨t,rfl⟩ := g.H.surjective x
    rw [fx]; exact Ioo_subset_Icc_self (g.interior hf t)
  obtain ⟨K,k,t,h⟩ := m f cf pf bd
  have fr : frontier K = range (coords e A B s ∘ g.X) := by
    rw [h]
    apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := g.H.surjective x
      exact ⟨y,by dsimp only; rw [fx]; rfl⟩
    rintro _ ⟨y,rfl⟩
    exact ⟨g.H y,by dsimp only; rw [fx]; rfl⟩
  have tgt (y : ℝ) := (w.2.2.1.rep (g.X y) (room' (Ioo_subset_Icc_self (g.interior hf y)))).1
  obtain ⟨cz,pz,inj⟩ := polar_embedding a b ab hs g.bounds.1.2.continuous g.degree g.periodic
    (fun y => zero_lt_one.trans (g.interior hf y).1) tgt
  refine ⟨jordan cz pz inj,?_,?_⟩
  · exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset t.around
      (TauCeti.subset_filledHull_of_frontier_subset t.compact.isBounded fr.subset))
  have cp : IsCompact (range (coords e A B s ∘ g.X)) :=
    fr ▸ t.compact.of_isClosed_subset isClosed_frontier t.compact.isClosed.frontier_subset
  have i : range (coords e A B s ∘ g.X) ⊆ ball 0 δ :=
    fr.symm.subset.trans (t.compact.isClosed.frontier_subset.trans k)
  exact fun _ y => sub (cp.filledHull_subset_ball i y)

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
