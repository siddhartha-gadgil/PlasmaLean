/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidHull

/-! # Closing the family of meridian disks by an isotopy relative to the boundary -/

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
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

/-- The two copies of the seam before identifying them. -/
def first : Turn := ⟨0,left_mem_Icc.mpr two_pi_pos.le⟩

/-- Final angular parameter. -/
def last : Turn := ⟨2*π,right_mem_Icc.mpr two_pi_pos.le⟩

/-- Parameter of the Alexander isotopy. -/
def fraction (t : Turn) : unitInterval :=
  ⟨(t:ℝ)/(2*π),div_nonneg t.property.1 two_pi_pos.le,(div_le_one two_pi_pos).mpr t.property.2⟩

/-- Disk boundary parameter in the unit circle convention. -/
def rim (a : ℝ) : Disk := ⟨Circle.exp a,mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩

/-- An explicit cyclic family of disk embeddings extending the labelled meridian. -/
structure Sweep (R z : ℝ → ℝ → ℝ) where
  base : Turn → ℂ ≃ₜ ℂ
  adjust : Turn → Disk ≃ₜ Disk
  joint : Continuous (fun p : Turn × Disk => base p.1 (adjust p.1 p.2))
  curve : ∀ t : Turn, ∀ a, base t (Circle.exp a) = sectionAt R z (a,t)
  stays : ∀ t a, adjust t (rim a) = rim a
  seam : ∀ x, base last (adjust last x) = base first (adjust first x)

/-- Correct the monodromy on the disk. All boundary points are held fixed. -/
theorem seam (A B : ℂ ≃ₜ ℂ)
    (e : ∀ a, B (Circle.exp a) = A (Circle.exp a)) :
    ∃ g : TauCeti.AmbientIsotopy Disk, (∀ t a, g.toContinuousMap (t,rim a) = rim a) ∧
      ∀ x, B (g.final x) = A x := by
  let l := A.trans B.symm
  have h (u : Circle) : l u = u := by
    obtain ⟨a,rfl⟩ := Circle.exp_surjective u
    exact (congrArg B.symm (e a).symm).trans (B.symm_apply_apply _)
  let m : Disk ≃ₜ Disk := (l.image Disk).trans (Homeomorph.setCongr (disk_fixed l h))
  have fixed (x : Disk) (hx : ‖(x:ℂ)‖ = 1) : m x = x :=
    Subtype.ext (h ⟨x,show (x:ℂ) ∈ sphere 0 1 by simpa [mem_sphere] using hx⟩)
  refine ⟨m.alexanderIsotopyClosedBall fixed,fun t a => ?_,fun x => ?_⟩
  · exact m.alexanderIsotopyClosedBall_apply_of_norm_eq_one fixed t (rim a) (Circle.norm_coe _)
  rw [Homeomorph.alexanderIsotopyClosedBall_final]
  exact B.apply_symm_apply (A x)

/-- The planar continuation closes up, including every label on the boundary. -/
theorem sweep (e : EmbeddedTorus R z) : Nonempty (Sweep R z) := by
  obtain ⟨F,hF,r⟩ := follow e
  obtain ⟨A,hA⟩ := disk0 e
  let B := fun t : Turn => A.trans (F t)
  have c (t : Turn) (a : ℝ) : B t (Circle.exp a) = sectionAt R z (a,t) := by
    dsimp only [B,Homeomorph.trans_apply]
    rw [hA,r _ t.property]
  obtain ⟨g,w,u⟩ := seam (B first) (B last) (by
    intro a
    rw [c,c]
    exact closed e a)
  let G := fun t : Turn => (g.isHomeomorph_apply (fraction t)).homeomorph _
  refine ⟨⟨B,G,?_,c,fun t a => w _ _,?_⟩⟩
  · have hf : Continuous fraction := (continuous_subtypeVal.div_const _).subtype_mk _
    have hq : Continuous (fun p : Turn × Disk => G p.1 p.2) :=
      g.toContinuousMap.continuous.comp ((hf.comp continuous_fst).prodMk continuous_snd)
    exact hF.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (A.continuous.comp (continuous_subtypeVal.comp hq)))
  intro x
  change B last (g.toContinuousMap (fraction last,x)) =
    B first (g.toContinuousMap (fraction first,x))
  rw [show fraction last = 1 from Subtype.ext (div_self two_pi_pos.ne'),
    show fraction first = 0 from Subtype.ext (zero_div _),g.map_zero_left]
  simpa only [TauCeti.AmbientIsotopy.final_apply] using u x

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
