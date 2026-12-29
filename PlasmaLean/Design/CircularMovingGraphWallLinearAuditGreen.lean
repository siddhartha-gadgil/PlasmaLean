/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditRecord

/-! # Distributional divergence pairing and Green formula on moving labels -/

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
namespace WallLinear
open WallClose

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable {φ : Space → ℝ} {Z : Space → Space}
    {Y : Type} [TopologicalSpace Y]

def green (D : Set Space) (X : ShellL2 D) (d : L2box D ℝ) (φ : Space → ℝ) :=
  (∫ y in D, ⟪X y,_root_.gradient φ y⟫) + ∫ y in D, ⟪d y,φ y⟫

theorem tested {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Space → E} (m : MemLp f 2 (volume.restrict D)) (x : L2box D E) :
    (∫ y in D, ⟪x y,f y⟫) = ⟪x,m.toLp f⟫ := by
  rw [L2.inner_def]
  exact integral_congr_ae (m.coeFn_toLp.mono fun _ h => by dsimp; rw [h])

theorem continuous_green (cp : IsCompact (closure D)) (c : ContDiff ℝ 1 φ)
    {X : Y → ShellL2 D} {d : Y → L2box D ℝ} (a : Continuous X) (b : Continuous d) :
    Continuous (fun y => green D (X y) (d y) φ) := by
  have g : Continuous (_root_.gradient φ) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (c.continuous_fderiv one_ne_zero)
  simp only [green,tested (mem cp g),tested (mem cp c.continuous)]
  exact (a.inner continuous_const).add (b.inner continuous_const)

theorem green_smooth (cp : IsCompact (closure D)) (d : ContDiff ℝ 1 Z)
    (c : ContDiff ℝ 1 φ) :
    green D ((mem cp d.continuous).toLp Z)
      ((mem cp (continuous_fieldDiv d)).toLp (fieldDiv Z)) φ =
      ∫ y in D, fieldDiv (fun z => φ z • Z z) y := by
  rw [green,div_pair cp d c]
  congr 1
  · apply integral_congr_ae
    filter_upwards [(mem cp d.continuous).coeFn_toLp] with x h
    rw [h]
  apply integral_congr_ae
  filter_upwards [(mem cp (continuous_fieldDiv d)).coeFn_toLp] with x h
  rw [h]

theorem surface_work (r : RegularMove Ψ) (i : CurvedFace) (g : Surface) (φ : Space → ℝ)
    (c : Continuous φ) :
    heightWork (movedPoint Ψ i) g φ =
      ⟪g,surface ((r.area_smooth i).continuous.mul (c.comp (r.point_smooth i).continuous))⟫ := by
  rw [heightWork,L2.inner_def]
  have z := (r.area_smooth i).continuous.mul (c.comp (r.point_smooth i).continuous)
  apply integral_congr_ae
  filter_upwards [(surface_mem z).coeFn_toLp] with x h
  change surface z x = _ at h
  rw [h,r.face_area,Real.inner_apply]
  simp only [Pi.mul_apply,Function.comp_apply]
  ring

theorem continuous_work (r : RegularMove Ψ) (i : CurvedFace) (c : Continuous φ)
    {g : Y → Surface} (d : Continuous g) :
    Continuous (fun y => heightWork (movedPoint Ψ i) (g y) φ) := by
  simp_rw [surface_work r i _ _ c]
  exact d.inner continuous_const

theorem smooth_work (r : RegularMove Ψ) {f : Label} (c : Continuous f)
    (e : ∀ z, ⟪Z (movedPoint Ψ i z),movedNormal Ψ i z⟫ = f z) (φ : Space → ℝ) :
    movedFlux Ψ i (fun y => φ y • Z y) = heightWork (movedPoint Ψ i) (surface c) φ := by
  apply integral_congr_ae
  filter_upwards [(surface_mem c).coeFn_toLp] with z h
  change surface c z = _ at h
  rw [r.flux_eq,real_inner_smul_left,e,r.face_area,h]

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
