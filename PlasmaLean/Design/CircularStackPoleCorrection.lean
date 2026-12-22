/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackPolePair
public import PlasmaLean.Design.CircularMovingFace

/-! # Classical Neumann corrections for the dipole frames -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

/-- Exterior Neumann data use angular area density, with the normal pointing
out of the exterior domain. The decaying potential may carry a monopole. -/
def NeumannSolvable (i : CurvedFace) :=
  ∀ q : AnglePoint → ℝ, ContDiff ℝ 2 q → Periodic q →
    ∃ b : HarmonicSide (core i.R i.z)ᶜ, MemLp b.Y 2 (volume.restrict (core i.R i.z)ᶜ) ∧
      flux i b.Y = q

theorem flux_periodic (i : CurvedFace) (Y : Space → Space) : Periodic (flux i Y) := by
  have per {d : AnglePoint} (h : ∀ q, i.toTestFace.map (q+d) = i.toTestFace.map q)
      (q : AnglePoint) : flux i Y (q+d) = flux i Y q := by
    simp only [flux,CurvedFace.area,jac_per h,h,i.per d h q]
  constructor
  · intro x y
    simpa using per i.emb.periodicTorus.torusMap_add_θ (x,y)
  · intro x y
    simpa using per i.emb.periodicTorus.torusMap_add_φ (x,y)

theorem dipole_flux_regular (i : CurvedFace) (μ : ℝ) {y : Space}
    (off : y ∉ range i.toTestFace.map) (u v : Space) :
    ContDiff ℝ 2 (flux i (dipole μ y u v)) := by
  have c : ContDiff ℝ 2 (dipole μ y u v ∘ i.toTestFace.map) := by
    have e : (dipole μ y u v ∘ i.toTestFace.map) =
        fun q => (-μ/4) • fderiv ℝ inverseCube (i.toTestFace.map q-y) (cross u v) :=
      funext fun q => dipole_value μ y u v (fun h => off ⟨q,h⟩)
    rw [e]
    apply contDiff_iff_contDiffAt.mpr
    intro q
    have h : i.toTestFace.map q - y ≠ 0 := sub_ne_zero.mpr (fun h => off ⟨q,h⟩)
    have d : ContDiffAt ℝ 2 (fderiv ℝ inverseCube) (i.toTestFace.map q-y) :=
      (inverseCube_contDiffOn.contDiffAt (isOpen_ne.mem_nhds h)).fderiv_right (by simp)
    have p : ContDiffAt ℝ 2 (fun z => i.toTestFace.map z-y) q :=
      (i.ak q trivial).contDiffAt.sub contDiffAt_const
    exact (contDiffAt_const (c := -μ/4)).smul ((d.comp q p).clm_apply contDiffAt_const)
  exact i.area_smooth.mul (c.inner ℝ i.normal_analytic.contDiff)

theorem NeumannSolvable.correction {i : CurvedFace} (h : NeumannSolvable i)
    {K : Set Space} (sub : range i.toTestFace.map ⊆ K) (μ : ℝ) (z : Frame K) :
    Nonempty (Correction i μ z.centre z.u z.v) := by
  have off : z.centre ∉ range i.toTestFace.map := fun m => z.outside (sub m)
  have per := flux_periodic i (dipole μ z.centre z.u z.v)
  obtain ⟨b,finite,eq⟩ := h _ (dipole_flux_regular i μ off z.u z.v).neg
    ⟨fun x y => congrArg Neg.neg (per.first x y),fun x y => congrArg Neg.neg (per.second x y)⟩
  exact ⟨⟨off,b,finite,eq⟩⟩

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
