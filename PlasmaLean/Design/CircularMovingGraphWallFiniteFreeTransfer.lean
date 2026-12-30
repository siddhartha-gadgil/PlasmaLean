/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeIndependent

/-! # Unrestricted lift independence for all physical fields, masses and energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ Φ χ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {P B V X Y Z : Space → Space} {f g : Label}

variable {γ : ℝ} {T : Space ≃ₜ Space}

include u in
theorem size_finite (w : Motion i o Ψ W f g V Φ) : ∃ a, Size V a := by
  have k : HasCompactSupport V :=
    (u.wall.cp.of_isClosed_subset (isClosed_tsupport _) (w.wall.supp.trans subset_closure))
  obtain ⟨A,a⟩ := k.exists_bound_of_continuous w.smooth.continuous
  obtain ⟨B,d⟩ := (k.fderiv ℝ).exists_bound_of_continuous (w.smooth.continuous_fderiv (by norm_num))
  exact ⟨max A B,fun x => ⟨le_max_of_le_left (a x),le_max_of_le_right (d x)⟩⟩

/-- Relabelling arbitrary common lifts, with no quantitative restriction
on either displacement. All three magnetic fields, both densities,
energy, thermal cost and density error are unchanged. -/
theorem free_transfer (u : WallData v H μ p q b i o U J D W Ψ C)
    (w : Motion i o Ψ W f g V Φ) (z : Motion i o Ψ W f g X T)
    (globalB : GlobalMagnetic (v.field H)) (r : Trial v W γ) :
    ∃ s : Trial v W γ, SameTrial H μ p q V X Φ T r s := by
  obtain ⟨hi,hm,ho⟩ := free_independent u globalB w z
  obtain ⟨_,sv⟩ := size_finite u w
  obtain ⟨_,sx⟩ := size_finite u z
  have si := inner_side v
  have sm := middle_side u
  have so := outer_side u
  obtain ⟨A,a,e⟩ := (plasma_iff si z.map).mp
    ((hi.admissible _).mp ((plasma_iff si w.map).mpr ⟨_,r.inner,rfl⟩))
  obtain ⟨B,b,h⟩ := (plasma_iff sm z.map).mp
    ((hm.admissible _).mp ((plasma_iff sm w.map).mpr ⟨_,r.middle,rfl⟩))
  obtain ⟨E,c,k⟩ := (allowed_iff so z.map).mp
    ((ho.admissible _).mp ((allowed_iff so w.map).mpr ⟨_,r.outer,rfl⟩))
  have ri := mass_on si w.map w.smooth r.coreMass
  have rm := mass_on sm w.map w.smooth r.shellMass
  rw [hi.region] at ri
  rw [hm.region] at rm
  obtain ⟨n,cn,en⟩ := mass_from si z.map z.smooth _ ri
  obtain ⟨m,cm,em⟩ := mass_from sm z.map z.smooth _ rm
  let s : Trial v W γ := ⟨A,B,E,n,m,a,b,c,cn,cm⟩
  refine ⟨s,e.symm,h.symm,k.symm,en.symm,em.symm,?_,?_,?_⟩
  · simp only [s,Trial.changeEnergy,
      energy_formula si w.map w.smooth sv r.inner r.coreMass,
      energy_formula sm w.map w.smooth sv r.middle r.shellMass,
      energy_formula si z.map z.smooth sx a cn,energy_formula sm z.map z.smooth sx b cm,
      vacuum_change so.md w.smooth w.map,vacuum_change so.md z.smooth z.map,
      hi.region,hm.region,ho.region,e,h,k,en,em]
  · simp only [s,Trial.internal,
      ← (moved_heat si w.map w.smooth r.coreMass (μ*p)).2,
      ← (moved_heat sm w.map w.smooth r.shellMass (μ*q)).2,
      ← (moved_heat si z.map z.smooth cn (μ*p)).2,
      ← (moved_heat sm z.map z.smooth cm (μ*q)).2,
      hi.region,hm.region,en,em]
  · simp only [s,densityDistance,hi.region,hm.region,en,em]

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
