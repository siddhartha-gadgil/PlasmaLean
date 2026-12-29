/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteCollar

/-! # Normal column correction with arbitrary tangential component -/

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


variable {T : ℝ → Plane → Space} {d : ℝ → Plane → ℝ}

/-- The free transverse slip may depend on both time and angle. -/
def SlipData (o : CurvedFace) (T : ℝ → Plane → Space) :=
  T 0 = 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ),
    (∀ z, ContDiffAt ℝ 3 (Function.uncurry T) (t,z)) ∧ Single o (T t)

theorem no_slip (o : CurvedFace) : SlipData o 0 :=
  ⟨rfl,Eventually.of_forall fun _ => ⟨fun _ => contDiffAt_const,fun _ _ _ => rfl⟩⟩

def columnChange (Ψ : Space ≃ₜ Space) (o : CurvedFace)
    (R : ℝ → Space ≃ₜ Space) (d : ℝ → Plane → ℝ) (T : ℝ → Plane → Space)
    (t : ℝ) (z : Plane) :=
  Material.F R t (movedPoint Ψ o z)
    (fillNormal Ψ o (fun y => (d t y)⁻¹ / Material.J R t (movedPoint Ψ o y) - 1) (T t) z)

theorem SmoothClock.pos (a : SmoothClock W R) (t : ℝ) (x : Space) :
    0 < Material.J R t x := by
  obtain ⟨_,g⟩ := a.chart t
  exact Gap.positive g x

include u

theorem smooth_change (a : SmoothClock W R) (r : SlipData o T) (z : d 0 = 1)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), (∀ z, ContDiffAt ℝ 3 (Function.uncurry d) (t,z)) ∧
      Response u R γ t (d t)) :
    SlipData o (columnChange Ψ o R d T) := by
  constructor
  · funext y
    simp [columnChange,fillNormal,r.1,z,first_J a.initial]
  filter_upwards [r.2,h] with t e b
  constructor
  · intro y
    have f : ContDiffAt ℝ 3 (fun w : ℝ × Plane => (w.1,movedPoint Ψ o w.2)) (t,y) :=
      contDiffAt_fst.prodMk (((u.reg.point_smooth o).of_le (by norm_num)).comp contDiff_snd).contDiffAt
    have k : ContDiffAt ℝ 3 (fun w : ℝ × Plane => movedNormal Ψ o w.2) (t,y) :=
      (((u.reg.normal_smooth o).of_le (by norm_num)).comp contDiff_snd).contDiffAt
    have j := ((a.det.of_le (by norm_num)).contDiffAt.comp _ f)
    have m := ((a.frame.of_le (by norm_num)).contDiffAt.comp _ f)
    have l := ((b.1 y).inv (b.2.2.1 y).ne').div j (a.pos t _).ne'
    exact m.clm_apply ((e.1 y).add (((l.sub (contDiffAt_const (c:=(1:ℝ)))).sub
      ((e.1 y).inner ℝ k)).smul k))
  intro y x m
  simp only [columnChange,fillNormal,b.2.1.2 _ _ m,e.2 _ _ m,movedNormal_descends Ψ o _ _ m,
    movedPoint,m]

theorem column_det (a : SmoothClock W R) (d : ℝ → Plane → ℝ) (T : ℝ → Plane → Space)
    (t : ℝ) (y : Plane) :
    (Material.F R t (movedPoint Ψ o y) +
      InnerProductSpace.rankOne ℝ (columnChange Ψ o R d T t y) (movedNormal Ψ o y)).det =
      (d t y)⁻¹ := by
  have p := a.pos t (movedPoint Ψ o y)
  have i := invertible p
  rw [updated_det _ _ _ i,columnChange,i.inverse_apply_self,fillNormal,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,u.reg.normal_unit,one_pow,
    real_inner_comm (movedNormal Ψ o y)]
  change Material.J R t (movedPoint Ψ o y) * _ = _
  field_simp
  ring

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
