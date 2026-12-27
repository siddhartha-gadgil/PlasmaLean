/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorIntersection
public import PlasmaLean.Design.CircularSweepPeriod

/-! # Two twist sections inside a prescribed return disk -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

variable {p : Poly}

/-- A whole band around the reference section is inside the protected disk. -/
def InteriorSeed.Launched (s : InteriorSeed p) (d : ℝ) : Prop :=
  (∀ t, s.d.Z t ∈ ball (0:Plane) d) ∧
    ∃ r : ℝ, 0 < r ∧ r ≤ s.r ∧ MapsTo s.d.chart.C (band s.f r) (ball 0 d)

theorem InteriorSeed.launched (s : InteriorSeed p) {d : ℝ}
    (sub : s.collar ⊆ {x | infDist x mirrorAxis < d}) : s.Launched d := by
  suffices h : ∀ t, s.d.Z t ∈ ball (0:Plane) d from ⟨h,s.disk_band h⟩
  intro t
  have e := central_zero s.d s.launch (-t)
  rw [neg_neg] at e
  have eq : s.R (-t) 0 = 1 + (s.d.Z t).1 := by
    simpa [torusMap,cylPoint,point,position,circle,coordVec] using
      congrArg (fun x : Space => x 0) e
  have pos : 0 < 1 + (s.d.Z t).1 := eq ▸ (s.tor.2.1 1 one_pos).R_pos (-t) 0
  rw [Metric.mem_ball,dist_zero_right]
  refine (plane_le_radius 0 _ pos).trans_lt ?_
  apply sub
  apply s.contains
  exact ⟨(-t,0),e⟩

theorem interior_launch_pair (sm : SmallInterior p) (hh : IsHarmonic p)
    {a : ℝ} (ha : 0 < a) {V : Set Space} (sub : {x | infDist x mirrorAxis < a} ⊆ V)
    {d : ℝ} (pd : 0 < d) :
    ∃ i o : InteriorSeed p, i.collar ⊆ V ∧ o.collar ⊆ V ∧ Disjoint i.collar o.collar ∧
      i.collar ⊆ core o.R o.z ∧ closure (core i.R i.z) ⊆ core o.R o.z ∧
      core i.R i.z ⊂ core o.R o.z ∧ closure (core o.R o.z) ⊆ V ∧
      i.Launched d ∧ o.Launched d := by
  obtain ⟨i,o,ic,oc,dis,ins,cl,strict,cout⟩ :=
    interior_seed_pair sm hh (lt_min ha pd) (Subset.refl _)
  have inc : {x | infDist x mirrorAxis < min a d} ⊆ V :=
    fun _ h => sub (lt_min_iff.mp (show infDist _ mirrorAxis < min a d from h)).1
  have small : {x | infDist x mirrorAxis < min a d} ⊆ {x | infDist x mirrorAxis < d} :=
    fun _ h => (lt_min_iff.mp (show infDist _ mirrorAxis < min a d from h)).2
  exact ⟨i,o,ic.trans inc,oc.trans inc,dis,ins,cl,strict,cout.trans inc,
    i.launched (ic.trans small),o.launched (oc.trans small)⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
