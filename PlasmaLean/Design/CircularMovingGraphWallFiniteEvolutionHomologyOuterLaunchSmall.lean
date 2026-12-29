/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchKinetic

/-! # Arbitrarily small smooth instantaneous data without any continuation -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


include u

/-- For every sufficiently small nonzero pair of expansion and translation
rates, smooth data exist with arbitrarily small C¹ norm and positive kinetic
energy below any given threshold. They solve all equations at launch.
Agreement even on an arbitrarily thin one-sided outer collar is impossible
for any genuine solution on a nondegenerate interval through launch. -/
theorem small_obstruction (pm : 0 < μ) (pq : q ≤ p) (p₀ : 0 ≤ q)
    (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ d : ℝ × Space in 𝓝[≠] 0, ∃ V R,
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ Ω ∩ W ∩ (closure (core v.R v.z))ᶜ ∧ Size V ε ∧
      (∃ D, IsOpen D ∧ frontier (core v.S v.w) ⊆ D ∧ EqOn V (Outer.Affine.change d) D) ∧
      MotionOn v W (Drift.paths R) univ ∧
      Solution v H W μ p q ρ σ γ (Drift.paths R) {0} ∧
      Material.velocity R 0 = V ∧ Material.acceleration R 0 = 0 ∧
      motionEnergy v μ ρ σ (Drift.paths R) 0 ∈ Ioo 0 ε ∧
      (∀ (m : Paths) (I : Set ℝ), IsPreconnected I → 0 ∈ I → I.Nontrivial →
        Solution v H W μ p q ρ σ γ m I →
        ∀ D, IsOpen D → frontier (core v.S v.w) ⊆ D →
          ¬ EqOn (Material.velocity m.shell 0) V (D ∩ (core v.S v.w \ core v.R v.z))) := by
  obtain ⟨D,φ,g,b,l,M,_,j⟩ := local_family u pm.le pq p₀ pr ps pg a h
  let L := core v.S v.w \ core v.R v.z
  let f := fun d : ℝ × Space => M * ‖d‖
  let B := fun d => volume.real (core v.R v.z) * (μ*ρ*(f d)^2) +
    volume.real L * (μ*σ*(f d)^2)
  have s : Continuous f := continuous_const.mul continuous_id.norm
  have t : Continuous B :=
    (continuous_const.mul (continuous_const.mul (s.pow 2))).add
      (continuous_const.mul (continuous_const.mul (s.pow 2)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (s.continuousAt.eventually (gt_mem_nhds (show f 0 < ε by simpa [f] using pe))),
    mem_nhdsWithin_of_mem_nhds
      (t.continuousAt.eventually (gt_mem_nhds (show B 0 < ε by simpa [B,f] using pe)))]
    with d nd i w
  obtain ⟨c,e,r,⟨R,y,o,_,z,x⟩,_⟩ := j d nd
  have a : Regular R := y.inner
  have k : Size (Material.velocity R 0) (f d) := z.symm ▸ e
  refine ⟨_,R,c,l.compact.smul_right,(tsupport_smul_subset_left φ _).trans l.shell,
    fun x => ⟨(e x).1.trans i.le,(e x).2.trans i.le⟩,⟨D,g,b,r⟩,y,o,z,x,
    ⟨active_energy u a g b (z.symm ▸ r) nd pm pr ps,?_⟩,?_⟩
  · have cp : IsCompact (closure L) :=
      v.dom.co.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
    exact lt_of_le_of_lt (add_le_add
      (kinetic_upper a k v.dom.ci v.dom.oi.measurableSet pm.le pr.le)
      (kinetic_upper a k cp (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet) pm.le ps.le)) w
  intro m I j n h l S o f a
  apply nd
  exact rigid_collar u pm.le pq p₀ l j n h (o.inter g) (subset_inter f b)
    (fun _ p => (a ⟨p.1.1,p.2⟩).trans (r p.1.2))

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
