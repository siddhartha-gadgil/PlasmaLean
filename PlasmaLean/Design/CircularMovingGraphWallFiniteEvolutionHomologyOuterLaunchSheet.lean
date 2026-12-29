/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNormal

/-! # Continuous work of the pressure difference quotient on the sheet -/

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
variable {d : ℝ × Space}


def sheet (Ψ : Space ≃ₜ Space) (o : CurvedFace) (L : Space → Matrix) (Z : Space → Space) :=
  movedFlux Ψ o (fun x => L x (Z x))

def normalWork (Ψ : Space ≃ₜ Space) (o : CurvedFace) (B : Space → Space)
    (Q R : ℝ → Space ≃ₜ Space) (p γ t : ℝ) :=
  sheet Ψ o (secant (loadMap B Q R p γ) t) (Material.velocity R t)

include u

theorem sheet_int {L : Space → Matrix}
    (h : ∀ x ∈ range (Forms.torusMap v.S v.w), ContinuousAt L x)
    (k : Continuous Z) :
    Integrable (areaRate Ψ o (fun x => L x (Z x))) cellMeasure := by
  have d := (u.reg.point_smooth o).continuous
  have j : Continuous (L ∘ movedPoint Ψ o) :=
    continuous_iff_continuousAt.mpr fun y =>
      (h _ (by rw [u.last]; exact mem_range_self y)).comp d.continuousAt
  exact cell_integrable ((u.reg.area_smooth o).continuous.mul
    ((j.clm_apply (k.comp d)).inner (u.reg.normal_smooth o).continuous))

theorem sheet_factor {L : ℝ → Space → Matrix}
    (h : ∀ x ∈ range (Forms.torusMap v.S v.w), ContinuousAt (L 0) x)
    (d : ∀ x ∈ range (Forms.torusMap v.S v.w), ContinuousAt (L t) x)
    (k : Continuous Z) :
    t * sheet Ψ o (secant L t) Z = sheet Ψ o (L t) Z - sheet Ψ o (L 0) Z := by
  simp only [sheet,flux_rate u.reg]
  rw [← integral_sub (sheet_int u d k) (sheet_int u h k),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [areaRate]
  have e (x : Space) : t • secant L t x (Z x) = L t x (Z x) - L 0 x (Z x) :=
    congrArg (fun A : Matrix => A (Z x)) (secant_mul L t x)
  rw [mul_left_comm,← real_inner_smul_left,e,inner_sub_left,mul_sub]

theorem smooth_at_sheet (g : MotionOn v W m I) (l : Launch m)
    (a : Extension (core v.S v.w) W m.shell V R) (γ : ℝ)
    (h : x ∈ range (Forms.torusMap v.S v.w)) :
    ContDiffAt ℝ 1 (Function.uncurry (loadMap v.G m.shell R (μ*q) γ)) (0,x) := by
  obtain ⟨Ω,k,b,c⟩ := (middle_side u).ext
  have e := ((shell_face v.dom.oi v.dom.oo v.nested).subset ((Faces.last u).subset h)).1
  exact load_smooth g.shell a.regular l.2.1 a.base (c.contDiffAt (k.mem_nhds (b e))) _ _

theorem loads (g : MotionOn v W m I) (l : Launch m)
    (a : Extension (core v.S v.w) W m.shell V R) (γ : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ range (Forms.torusMap v.S v.w),
      ContinuousAt (loadMap v.G m.shell R (μ*q) γ t) x := by
  let L := loadMap v.G m.shell R (μ*q) γ
  let E := {y | ContDiffAt ℝ 1 (Function.uncurry L) y}
  have o : IsOpen E := isOpen_iff_mem_nhds.mpr fun _ h => ContDiffAt.eventually h (by simp)
  have i : {(0:ℝ)} ×ˢ range (Forms.torusMap v.S v.w) ⊆ E := by
    rintro ⟨t,x⟩ ⟨rfl : t = 0,hx⟩
    exact smooth_at_sheet u g l a γ hx
  obtain ⟨A,B,r,_,b,s,e⟩ := generalized_tube_lemma isCompact_singleton
    v.dom.outer.periodicTorus.isCompact_range_torusMap o i
  filter_upwards [r.mem_nhds (b (mem_singleton _))] with t ht
  intro x hx
  have c : ContDiffAt ℝ 1 (Function.uncurry L) (t,x) := @e (t,x) ⟨ht,s hx⟩
  exact c.continuousAt.comp (f:=fun x => (t,x)) (continuous_const.prodMk continuous_id).continuousAt

theorem normal_cont (g : MotionOn v W m I) (l : Launch m)
    (a : Extension (core v.S v.w) W m.shell V R) (γ : ℝ) :
    ContinuousAt (normalWork Ψ o v.G m.shell R (μ*q) γ) 0 := by
  let f := fun z : ℝ × Plane => (z.1,movedPoint Ψ o z.2)
  have c : Continuous f := continuous_fst.prodMk ((u.reg.point_smooth o).continuous.comp continuous_snd)
  unfold normalWork sheet
  simp_rw [flux_rate u.reg]
  apply continuous_cell
  intro y
  have i : movedPoint Ψ o y ∈ range (Forms.torusMap v.S v.w) := by
    rw [u.last]; exact mem_range_self y
  have j := secant_near (smooth_at_sheet u g l a γ i)
  filter_upwards [(c.tendsto (0,y)).eventually j] with z hz
  have r := (hz.comp (f:=f) c.continuousAt).clm_apply
    (((smooth_velocity a.regular).continuous.comp c).continuousAt)
  exact ((u.reg.area_smooth o).continuous.comp continuous_snd).continuousAt.mul
    (r.inner ((u.reg.normal_smooth o).continuous.comp continuous_snd).continuousAt)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
