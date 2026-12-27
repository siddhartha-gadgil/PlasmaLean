/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallGap

/-! # Transferring the load bound for one pressure trace -/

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

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace CurvedFace

variable {i : CurvedFace} {D : Set Space}

def traceVector (i : CurvedFace) (l : ℝ) (X : Space → Space) : Plane → Space :=
  fun q => i.area q • (l • X (i.toTestFace.map q))

theorem work_X (i : CurvedFace) (l : ℝ) (f : Plane → ℝ) (A : Space → Space) :
    i.loadWork f (i.traceVector l i.X) A = i.loadInnerResponse f l A := by
  unfold loadWork traceVector loadInnerResponse loadSurfaceRate
  apply integral_congr_ae
  filter_upwards with q
  simp only [loadNormalSpeed,Complex.ofReal_re,real_inner_smul_left,Pi.smul_apply]
  ring

theorem work_Y (i : CurvedFace) (l : ℝ) (f : Plane → ℝ) (A : Space → Space) :
    i.loadWork f (i.traceVector l i.Y) A = i.loadResponse f l A := by
  unfold loadWork traceVector loadResponse loadSurfaceRate
  apply integral_congr_ae
  filter_upwards with q
  simp only [loadNormalSpeed,Complex.ofReal_re,real_inner_smul_left,Pi.smul_apply]
  ring

/-- Move just the tangential density in the surface functional.
All the domains and test fields in this lemma are fixed. -/
theorem LoadStokes.error (h : i.LoadStokes D) (sub : range i.toTestFace.map ⊆ closure D)
    {η : ℝ} (pe : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V W : Plane → Space} {f : Plane → ℝ},
      Continuous V → i.SmallTangential (V-W) δ → ContDiff ℝ 1 f → Periodic f →
      ∀ {A : Space → Space}, ClosedTest (closure D) A →
      (i.loadWork f V A - i.loadWork f W A)^2 ≤ η*i.loadHalf f*(∫ x in D, ‖A x‖^2) := by
  obtain ⟨C,p,b⟩ := h.work
  refine ⟨√(η/C),by positivity,?_⟩
  intro V W f cv err cf pf A test
  have cw : Continuous W := by simpa using cv.sub err.cont
  have ca : Continuous (A ∘ i.toTestFace.map) := by
    obtain ⟨_,_,m,c,_⟩ := test
    exact c.continuousOn.comp_continuous i.ak.continuous (fun _ => m (sub (mem_range_self _)))
  rw [← loadWork_sub cf.continuous cv cw ca]
  have y := b test ca cf pf err
  rwa [Real.sq_sqrt (by positivity : 0 ≤ η/C),mul_div_cancel₀ η p.ne'] at y

theorem SmallTangential.mono {V : Plane → Space} {M N : ℝ} (h : i.SmallTangential V M)
    (le : M ≤ N) : i.SmallTangential V N := by
  obtain ⟨r,s,h⟩ := h
  refine ⟨r,fun k => ⟨(s k).smooth,(s k).per,?_⟩,h⟩
  intro q hq
  exact ⟨((s k).small q hq).1.trans le,((s k).small q hq).2.trans le⟩

end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow
