/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthOdd

/-! # Uniform phase cap from the even part and the exact sign test -/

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

/-- Integrating the angular polynomials uses the equations for the first two
moments alone. In the existing moment lemma we only need its auxiliary shape
inequality at the origin, where it follows from the sign of the count.
Positivity on the whole momentum space will be imposed separately. -/
theorem moments (m : Mixture) (s : Space →ₗ[ℝ] Space) (j : Space)
    (pq : 0 < q) (pl : 0 < l) (pn : 0 ≤ P + thirdTrace s) :
    Exact m q (m.number l P s) P j s (m.profile q l P j s) := by
  let k := m.moments l
  have b := k.count_nonneg pn l
  refine m.exact_profile (Rₘ:=0) pl ⟨b,by ring,k.rest q l j,k.current pq pl j,
    k.stress_prescribed pl,?_⟩
  intro u r
  rw [norm_le_zero_iff.mp r]
  have e : k.count l (P + thirdTrace s) ∈
      Icc (k.count l (P + thirdTrace s) / 2) (3 * k.count l (P + thirdTrace s) / 2) :=
    ⟨by linarith only [b],by linarith only [b]⟩
  simpa only [shape,inner_zero_right,add_zero,Layer.tensor,tracefree,norm_zero,
    zero_pow (by norm_num : 2 ≠ 0),mul_zero,zero_div,sub_zero,Finset.sum_const_zero] using
    And.intro e (And.intro e e)

theorem extend {A : ℝ} {f g : Space → ℝ}
    (e : Envelope Rₘ (C * A) g) (s : Continuous f) (h : ∀ p, 0 ≤ f p)
    (k : ∀ p, f p + f (-p) = 2 * g p) :
    Envelope Rₘ (2*C * A) f := by
  have b (p : Space) : f p ≤ 2 * g p := by linarith only [k p,h (-p)]
  refine ⟨s,closure_minimal ?_ isClosed_closedBall,
    fun p => ⟨h p,(b p).trans ?_⟩⟩
  · intro p u
    apply e.support
    apply subset_tsupport
    intro z
    change g p = 0 at z
    exact u (le_antisymm ((b p).trans_eq (by rw [z,mul_zero])) (h p))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (e.value p).2 zero_le_two

/-- The common factor two in the kinetic phase cap absorbs *all* nonnegative
dipoles, including the limiting one that vanishes in an individual direction. -/
theorem physical (m : Mixture) (s : Space →ₗ[ℝ] Space)
    (pq : 0 < q) (pl : 0 < l) (pn : 0 ≤ P + thirdTrace s)
    (base : m.Physical q l P Rₘ C 0 s)
    (h : ∀ p, 0 ≤ (m.profile q l P j s).val p) :
    m.Physical q l P Rₘ (2*C) j s := by
  refine ⟨moments m s j pq pl pn,?_,?_,?_⟩
  · exact extend base.D (density_cont ..) (fun p => h (0,p)) (parity m q l P j s 0)
  · exact extend base.T (density_cont ..) (fun p => h (1,p)) (parity m q l P j s 1)
  exact extend base.E (density_cont ..) (fun p => h (2,p)) (parity m q l P j s 2)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
