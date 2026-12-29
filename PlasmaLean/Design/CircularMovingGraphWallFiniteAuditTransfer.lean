/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditIndependent
public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditEnergy

/-! # Relabelling arbitrary trial fields and masses without changing any physical reading -/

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

namespace Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

/-- Relabelling preserves all five physical fields, total excess, relative
compression and integrated density error on the common physical regions. -/
structure SameTrial (H : Space → Space) (μ p q : ℝ)
    (V X : Space → Space) (Φ T : Space ≃ₜ Space) (r s : Trial v W γ) : Prop where
  coreField : pushField Φ (v.F+r.X) = pushField T (v.F+s.X)
  shellField : pushField Φ (v.G+r.Y) = pushField T (v.G+s.Y)
  gapField : pushField Φ (H+v.correction.Y+r.Z) = pushField T (H+v.correction.Y+s.Z)
  coreDensity : pushMass Φ r.n = pushMass T s.n
  shellDensity : pushMass Φ r.m = pushMass T s.m
  energy : r.changeEnergy H V μ p q = s.changeEnergy H X μ p q
  thermal : r.internal V μ p q = s.internal X μ p q
  density : densityDistance r Φ = densityDistance s T

/-- The relabelling can be made in either direction, for each exponent and trial.
It reuses the physical fields themselves, without minimizing a vacuum competitor. -/
theorem transfer (u : WallData v H μ p q b i o U J D W Ψ C)
    (w : Motion i o Ψ W f g V Φ) (z : Motion i o Ψ W f g X T)
    (sv : Size V (1/4)) (sx : Size X (1/4)) (r : Trial v W γ) :
    ∃ s : Trial v W γ, SameTrial H μ p q V X Φ T r s := by
  obtain ⟨hi,hm,ho⟩ := independent u w z sv sx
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
  rw [hi.region.image] at ri
  rw [hm.region.image] at rm
  obtain ⟨n,cn,en⟩ := mass_from si z.map z.smooth _ ri
  obtain ⟨m,cm,em⟩ := mass_from sm z.map z.smooth _ rm
  let s : Trial v W γ := ⟨A,B,E,n,m,a,b,c,cn,cm⟩
  refine ⟨s,e.symm,h.symm,k.symm,en.symm,em.symm,?_,?_,?_⟩
  · simp only [s,Trial.changeEnergy,
      energy_formula si w.map w.smooth sv r.inner r.coreMass,
      energy_formula sm w.map w.smooth sv r.middle r.shellMass,
      energy_formula si z.map z.smooth sx a cn,energy_formula sm z.map z.smooth sx b cm,
      vacuum_change so.md w.smooth w.map,vacuum_change so.md z.smooth z.map,
      hi.region.image,hm.region.image,ho.region.image,e,h,k,en,em]
  · simp only [s,Trial.internal,
      ← (moved_heat si w.map w.smooth r.coreMass (μ*p)).2,
      ← (moved_heat sm w.map w.smooth r.shellMass (μ*q)).2,
      ← (moved_heat si z.map z.smooth cn (μ*p)).2,
      ← (moved_heat sm z.map z.smooth cm (μ*q)).2,
      hi.region.image,hm.region.image,en,em]
  · simp only [s,densityDistance,hi.region.image,hm.region.image,en,em]

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
