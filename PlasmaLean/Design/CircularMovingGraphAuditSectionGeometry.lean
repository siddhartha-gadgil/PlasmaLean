/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditSectionTurn

/-! # Geometry, return through the section disk, and both rotation numbers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

namespace ReferenceAudit

variable {P : Poly} (s : InteriorSeed P)

theorem section_point (a : ℝ) :
    point (0,s.d.Z a) = torusMap s.R s.z (-a,0) := by
  have ht : (0:ℝ) ∈ Ioo (-(2*π)) (2*π) := ⟨neg_neg_of_pos two_pi_pos,two_pi_pos⟩
  have init : s.F.u (s.d.Z a) 0 = s.d.Z a := (interior_subset (s.launch a)).1
  have h : slice s.R s.z (-a,0) = s.d.Z a := by
    simp [slice,s.d.radial,s.d.height,s.d.turn.chart _ _ ht,init]
  rw [← h]
  exact point_slice s.R s.z (-a,0)

theorem simple (a b : ℝ) (eq : s.d.Z a = s.d.Z b) :
    ∃ m : ℤ, a = b + m • (2*π) := by
  obtain ⟨m,_,e⟩ := s.tor.2.2.2.2.1.injective (-a,0) (-b,0)
    (by rw [← section_point,← section_point,eq])
  refine ⟨m,?_⟩
  have h : -b = -a + 2*π*m := congrArg Prod.fst e
  rw [zsmul_eq_mul]
  linarith

/-- The section, annulus and solid torus are independent of the amplitude.
The origin of the section is the intersection with the prescribed spine. -/
structure Torus : Prop where
  disk : ∃ e : ℂ ≃ₜ Plane, e '' closedBall 0 1 = Disk s ∧
    e '' sphere 0 1 = range s.d.Z ∧ 0 ∈ interior (Disk s) ∧
    ∀ y ∈ Disk s, 0 < 1+y.1
  sectionEq : ∀ t, point (0,s.d.Z t) = torusMap s.R s.z (-t,0)
  period : Function.Periodic s.d.Z (2*π)
  injective : ∀ a b, s.d.Z a = s.d.Z b → ∃ m : ℤ, a = b + m • (2*π)
  bandOpen : IsOpen (band s.f s.r)
  excludes : ∀ q ∈ band s.f s.r, s.d.chart.C q ≠ 0
  labels : (∀ q, s.d.chart.C (q + (2*π,0)) = s.d.chart.C q) ∧
    ∀ x ∈ band s.f s.r, ∀ y ∈ band s.f s.r, s.d.chart.C x = s.d.chart.C y →
      ∃ k : ℤ, x = y + k • ((2*π,0) : Plane)
  turn : ∀ l : ℝ, 0 < l → Section s l
  suspension : ∀ l : ℝ, 0 < l → Straight s.R s.z (l • target P) s.ι
  transform : 1/3 ≤ |s.ι| ∧ s.ι = s.d.k - s.d.Ω/(2*π)
  frequency : 0 < s.γ ∧ ∀ j : ℕ, 0 < j → ∀ m : ℤ,
    2*s.γ / (j:ℝ) ≤ |j*s.ι-m| ∧ 2*s.γ / (j:ℝ) ≤ |j*(s.d.Ω/(2*π))-m|
  solid : Solid.Centered s.R s.z

theorem torus {a b d : ℝ} (pa : 0 < a)
    (rad : s.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo a b})
    (vac : VacuumField domain (target P)) (sub : s.collar ⊆ domain)
    (la : s.Launched d) (disk : ReturnDisk (target P) d)
    (solid : Solid.Centered s.R s.z) : Torus s := by
  have center : circle 0 ∈ mirrorAxis := ⟨0,⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩,rfl⟩
  have onAxis : circle 0 ∈ core s.R s.z := core_inner (a := a)
    (fun q => (rad (s.contains (mem_range_self q))).1.le)
    (show infDist (circle 0) mirrorAxis < a from (infDist_zero_of_mem center).trans_lt pa)
  have cp : IsCompact (closure (core s.R s.z)) := by
    obtain ⟨φ,c,_,e,_⟩ := solid.filled
    rw [← e]
    exact isCompact_range c.continuous
  obtain ⟨e,full,bd,zero,half⟩ := disk_chart s
  obtain ⟨eq,pg,dioph,_⟩ := AxisAudit.frequencies s
  refine ⟨⟨e,full,bd,zero cp onAxis,half⟩,section_point s,s.d.per,simple s,
    band_open s.af.continuous _,?_,⟨fun q => (chart_periodic s.d q).1,
      fun _ hx _ hy => chart_deck s.d (s.ins hx) (s.ins hy)⟩,
    fun _ pl => section_at s vac sub la disk pl,
    fun _ pl => of_polynomial s.tor s.an pl,⟨s.tor.2.2.2.2.2.1,eq⟩,⟨pg,dioph⟩,solid⟩
  intro q hq hz
  obtain ⟨u,e₀,_,h⟩ := ((section_at s vac sub la disk one_pos).2.1 q hq).1
  have m := (h 0 ⟨neg_nonpos.mpr two_pi_pos.le,two_pi_pos.le⟩).2.1
  rw [e₀,hz,show point (0,0) = circle 0 by simp [point,position] ] at m
  have ht := (rad (thickening_subset_cthickening _ _ m)).1
  rw [infDist_zero_of_mem center] at ht
  exact pa.not_gt ht
end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
