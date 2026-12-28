/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarPresented

/-! # Borel moving-frame test kernels on the corrected interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl
open Forms Fields.QSRank
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {A B : ℝ → ℝ → ℝ} {q : AnglePoint}

structure PhysicalFace (Ψ : Space ≃ₜ Space) (j : CurvedFace) : Prop where
  reg : RegularMove Ψ
  shape : ∃ A B, EmbeddedTorus A B ∧ movedPoint Ψ j = torusMap A B

namespace PhysicalFace

theorem point (a : PhysicalFace Ψ j) : Continuous (movedPoint Ψ j) := by
  obtain ⟨_,_,emb,m⟩ := a.shape
  rw [m]
  exact emb.toPeriodicC2Torus.contDiff_torusMap.continuous

theorem rotation (a : PhysicalFace Ψ j) (q : AnglePoint) :
    ∃ O : Space ≃ₗᵢ[ℝ] Space, ∀ x, axes Ψ j q x = O x := by
  obtain ⟨_,_,emb,m⟩ := a.shape
  exact axes_rotation a.reg j emb m q

theorem speed (a : PhysicalFace Ψ j) : Continuous (poloidal Ψ j) := by
  obtain ⟨_,_,emb,m⟩ := a.shape
  obtain ⟨σ,o⟩ := oriented a.reg j m
  rw [funext (poloidal_eq emb m o)]
  exact (continuous_const (y := -σ)).smul
    ((emb.toPeriodicC2Torus.contDiff_torusMap.continuous_fderiv
      (by norm_num)).clm_apply continuous_const)

theorem normal (a : PhysicalFace Ψ j) : Continuous (outward Ψ j) :=
  (a.reg.normal_smooth j).continuous.neg

theorem first (a : PhysicalFace Ψ j) : Continuous (firstAxis Ψ j) := by
  obtain ⟨_,_,emb,m⟩ := a.shape
  exact (a.speed.norm.inv₀ (fun q => (speed_pos a.reg j emb m q).ne')).smul a.speed

theorem second (a : PhysicalFace Ψ j) : Continuous (secondAxis Ψ j) := by
  have h := (crossBilinear.continuous.comp a.normal).clm_apply a.first
  simp only [Function.comp_apply,crossBilinear_apply] at h
  exact h

theorem joint (a : PhysicalFace Ψ j) :
    Continuous (fun y : AnglePoint × Space => axes Ψ j y.1 y.2) := by
  unfold axes
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_snd.inner (a.first.comp continuous_fst)
  · exact continuous_snd.inner (a.second.comp continuous_fst)
  · exact continuous_snd.inner (a.normal.comp continuous_fst)

private theorem window_meas : Measurable (Function.uncurry window) := by
  unfold Function.uncurry window
  exact Measurable.ite (measurableSet_lt (continuous_snd.abs.measurable) measurable_fst)
    measurable_const measurable_const

private theorem lift_meas :
    Measurable (fun y : ℝ × Space => diskLift (window y.1) y.2) := by
  have c : Continuous (fun x : Space => diskBump.normed volume (lateral x)) :=
    (diskBump.contDiff_normed (n:=1)).continuous.comp
      ((WithLp.continuous_fst _ _ _).comp Lateral.split.continuous)
  have p : Continuous (fun y : ℝ × Space => (y.1,y.2 2)) :=
    continuous_fst.prodMk ((PiLp.continuous_apply 2 _ 2).comp continuous_snd)
  unfold diskLift
  exact (c.measurable.comp measurable_snd).mul (window_meas.comp p.measurable)

theorem disk_meas (a : PhysicalFace Ψ j) :
    Measurable (fun y : (AnglePoint × ℝ) × Space => disk Ψ j y.1.1 y.1.2 y.2) := by
  have m : Continuous (fun y : (AnglePoint × ℝ) × Space => (y.1.1,y.2)) := by fun_prop
  have j₁ := a.joint.comp m
  have j₂ : Continuous (fun y : (AnglePoint × ℝ) × Space => y.1.2) := by fun_prop
  have c := j₂.prodMk j₁
  have h := lift_meas.comp c.measurable
  unfold disk
  exact h

theorem at_meas (a : PhysicalFace Ψ j) (q : AnglePoint) :
    Measurable (Function.uncurry (disk Ψ j q)) := by
  have h := a.disk_meas.comp
    (show Measurable (fun y : ℝ × Space => ((q,y.1),y.2)) by fun_prop)
  exact h

end PhysicalFace

/-- A local reading of the nonlinear three-dimensional current. The
observation window has physical radius one in each tangential plane
and normal thickness twice the time elapsed. -/
def probeCurrent (T e L Λ : ℝ) (f : ℝ → Total) (Ψ : Space ≃ₜ Space)
    (j : CurvedFace) (q : AnglePoint) (t : ℝ) :=
  ∫ x in closedBall (0:Space) (1+T), disk Ψ j q t x *
    ⟪kineticCurrent e L (f t) (x + Λ • movedPoint Ψ j q),secondAxis Ψ j q⟫

/-- All centers are handled with one representative and one null set of
times, avoiding separate exceptional sets for moving cut points. -/
theorem probe_meas {f : ℝ → Total} (present : Presented T e L f)
    (a : PhysicalFace Ψ j) (Λ : ℝ) :
    ∃ K : AnglePoint × ℝ → ℝ, Measurable K ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ q, K (q,t) = probeCurrent T e L Λ f Ψ j q t := by
  obtain ⟨G,m,_,rep⟩ := present
  let U (q : AnglePoint) := Λ • movedPoint Ψ j q
  let F (y : AnglePoint × ℝ) (x : Space) := disk Ψ j y.1 y.2 x *
    ⟪G (y.2,x + U y.1),secondAxis Ψ j y.1⟫
  have c : Continuous U := (continuous_const (y := Λ)).smul a.point
  have me : Measurable (Function.uncurry F) := by
    have q : Measurable (fun y : (AnglePoint × ℝ) × Space => y.1.1) :=
      measurable_fst.comp measurable_fst
    have c₁ : Measurable (fun y : (AnglePoint × ℝ) × Space => G (y.1.2,y.2 + U y.1.1)) :=
      m.comp (show Measurable (fun y : (AnglePoint × ℝ) × Space => (y.1.2,y.2 + U y.1.1))
        from (by fun_prop : Continuous (fun y : (AnglePoint × ℝ) × Space =>
          (y.1.2,y.2 + U y.1.1))).measurable)
    have c₂ : Continuous (fun y : Space × Space => ⟪y.1,y.2⟫) :=
      continuous_fst.inner continuous_snd
    exact a.disk_meas.mul (c₂.measurable.comp (c₁.prodMk (a.second.measurable.comp q)))
  refine ⟨fun y => ∫ x in closedBall (0:Space) (1+T), F y x,
    me.stronglyMeasurable.integral_prod_right.measurable,?_⟩
  filter_upwards [rep] with t h q
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae
    ((measurePreserving_add_right volume (U q)).quasiMeasurePreserving.ae h)] with x hx
  unfold F
  rw [hx]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
