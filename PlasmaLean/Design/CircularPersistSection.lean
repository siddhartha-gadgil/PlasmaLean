/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistUniform
public import PlasmaLean.Design.CircularPersistOrbit
public import PlasmaLean.Design.CircularPersistCurve
public import PlasmaLean.Design.CircularPersistSeed

/-! # A common launch neighborhood for perturbed vacuum returns -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem section_stable (d : SectionWitness F R z ι) (h : IrrationalTorus p R z ι)
    (inside : ∀ x, d.Z x ∈ F.LaunchDomain) (vac : VacuumField domain (target p))
    {V : Set Space} (ov : IsOpen V) (cov : range (torusMap R z) ⊆ V) :
    ∃ r : ℝ, 0 < r ∧ cthickening r (range d.Z) ⊆ F.LaunchDomain ∧
      Stable (target p) (2*π) V (cthickening r (range d.Z)) := by
  let U := domain ∩ V
  have vu := vac.mono (vac.isOpen.inter ov) inter_subset_left
  let S := {a | Travels U (target p) (2*π) a}
  have sub : range d.Z ⊆ F.LaunchDomain ∩ interior S := by
    rintro _ ⟨x,rfl⟩
    refine ⟨inside x,mem_interior_iff_mem_nhds.mpr ?_⟩
    have path := seed_path F (inside x)
    have o := orbit d h inside x
    have m (t) (ht : t ∈ Icc (-(2*π)) (2*π)) :
        point (t,F.u (d.Z x) t) ∈ U :=
      ⟨h.in_domain (o t ht).1,cov (o t ht).1⟩
    have c {E : Type} [MetricSpace E] (f : Space → E) :
        TendstoUniformlyOn (fun _ : Plane => f) f (𝓝 (d.Z x)) U :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε pe =>
        Eventually.of_forall fun _ _ _ => by simpa using pe
    have j := joint two_pi_pos.le path vu vu.isOpen m m (fun t ht => (o t ht).2)
      (Eventually.of_forall fun _ => vu) (c _) (c _) tendsto_id
    exact j.1.mono fun _ e => e.1
  have op : IsOpen F.LaunchDomain := isOpen_interior
  obtain ⟨r,pr,inc⟩ := (curve_compact d).exists_cthickening_subset_open
    (op.inter isOpen_interior) sub
  exact ⟨r,pr,inc.trans inter_subset_left,stable two_pi_pos.le vac ov
    (curve_compact d).cthickening fun _ ha => interior_subset (inc ha).2⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
