/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularContractOrbit

/-! # Radial excursion of every partial trajectory in the mirror tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Kinetic.GCLittlejohn Contract Fields

def mirrorAxis : Set Euclid3 := circle '' Icc (-π) π

theorem mirrorAxis_nonempty : mirrorAxis.Nonempty :=
  ⟨circle 0,0,⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩,rfl⟩

theorem mirrorAxis_compact : IsCompact mirrorAxis :=
  isCompact_Icc.image (continuous_iff_continuousAt.mpr fun t => (circle_deriv t).continuousAt)

private theorem radial_lt {x : Euclid3} {r : ℝ}
    (h : ∃ s ∈ Ioo (-π) π, dist x (circle s) < r) : Metric.infDist x mirrorAxis < r := by
  obtain ⟨s,hs,b⟩ := h
  exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem
    (show circle s ∈ mirrorAxis from ⟨s,Ioo_subset_Icc_self hs,rfl⟩)) b

theorem TubeOrbit.radial {p : Poly} {m q r T : ℝ} {b : GCBirth}
    (h : TubeOrbit p m q r T b) (hh : IsHarmonic p) {t : ℝ} (ht : t ∈ Icc 0 T)
    {y : ℝ → Euclid3 × ℝ} (other : GCBirthOrbitOn (target p) m q b y t) :
    target p (y t).1 ≠ 0 ∧ BstarPar m q (target p) (y t).2 (y t).1 ≠ 0 ∧
      |Metric.infDist (y t).1 mirrorAxis - Metric.infDist b.1 mirrorAxis| ≤ r := by
  obtain ⟨ne,pos,current⟩ := h.all hh ht other
  obtain ⟨γ,orb,reg⟩ := h
  have start := radial_lt (reg 0 ⟨le_rfl,ht.1.trans ht.2⟩).2.2
  rw [orb.1] at start
  change Metric.infDist b.1 mirrorAxis < r at start
  refine ⟨ne,pos.ne',abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [Metric.infDist_nonneg (x := (y t).1) (s := mirrorAxis)]
  · linarith [Metric.infDist_nonneg (x := b.1) (s := mirrorAxis),radial_lt current]

end PlasmaLean.Circular.Construction.Flow.PhaseData
