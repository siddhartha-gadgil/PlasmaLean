/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchVacuumRate

/-! # Differentiating the material-side pressure for a fixed test -/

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


variable {Q : ℝ → Space ≃ₜ Space} {B : Space → Space}

def tractionMap (B : Space → Space) (Q R : ℝ → Space ≃ₜ Space)
    (p γ t : ℝ) (x : Space) : Matrix :=
  (Material.J R t x * (-readout B Q R p γ t x)) • (Material.F R t x).inverse

def tractionRate (B X V : Space → Space) (p γ : ℝ) (x : Space) : Matrix :=
  (-(‖B x‖^2 / 2 + p)) • (-fderiv ℝ V x) +
    (fieldDiv V x * (-(‖B x‖^2 / 2 + p)) - pressureRate B X V p γ x) •
      ContinuousLinearMap.id ℝ Space

theorem traction_eq (B : Space → Space) (Q R : ℝ → Space ≃ₜ Space) (p γ t : ℝ)
    (Z : Space → Space) :
    fluxPull (R t) ((-pressure B Q p γ t) • (Z ∘ (R t).symm)) =
      fun x => tractionMap B Q R p γ t x (Z x) := by
  funext x
  rw [fluxPull,Pi.smul_apply',Pi.neg_apply,Function.comp_apply,(R t).symm_apply_apply,
    map_smul,smul_smul]
  rfl

theorem traction_smooth (a : Regular Q) (c : Regular R) (l : Q 0 = Homeomorph.refl _)
    (z : R 0 = Homeomorph.refl _) (k : ContDiffAt ℝ 1 B x) (p γ : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (tractionMap B Q R p γ)) (0,x) := by
  have h : 0 < Material.J R 0 x := by rw [first_J z]; exact zero_lt_one
  have r := ((invertible h).contDiffAt_map_inverse (n:=1)).comp (0,x) (smooth_F c).contDiffAt
  exact ((smooth_J c).contDiffAt.mul (readout_smooth a c l z k p γ).neg).smul r

theorem traction_rate (a : Regular Q) (c : Regular R)
    (l : Q 0 = Homeomorph.refl _) (z : R 0 = Homeomorph.refl _)
    (k : ContDiffAt ℝ 1 B x) (p γ : ℝ) :
    secant (tractionMap B Q R p γ) 0 x =
      tractionRate B (Material.velocity Q 0) (Material.velocity R 0) p γ x := by
  have d := ((rate_J c 0 x).mul (readout_rate a c l z k p γ).neg).smul
    (inverse_rate c z x)
  simp only [Pi.mul_apply,Pi.neg_apply,first_J z,first_readout l z,first_F z,
    initial_Jdot c z,one_mul,← sub_eq_add_neg] at d
  rw [secant,dslope_same,tractionRate]
  rw [show (ContinuousLinearMap.id ℝ Space).inverse = ContinuousLinearMap.id ℝ Space by simp] at d
  exact d.deriv

include u

theorem sheet_deriv {L : ℝ → Space → Matrix}
    (h : ∀ x ∈ range (movedPoint Ψ o), ContDiffAt ℝ 1 (Function.uncurry L) (0,x))
    (b : Continuous Z) :
    HasDerivAt (fun t => sheet Ψ o (L t) Z) (sheet Ψ o (secant L 0) Z) 0 := by
  let E := {y | ContDiffAt ℝ 1 (Function.uncurry L) y}
  have o₁ : IsOpen E := isOpen_iff_mem_nhds.mpr fun _ h => ContDiffAt.eventually h (by simp)
  have i : {(0:ℝ)} ×ˢ range (Forms.torusMap v.S v.w) ⊆ E := by
    rw [← u.last]
    rintro ⟨t,x⟩ ⟨rfl : t = 0,hx⟩
    exact h x hx
  obtain ⟨A,B,r,_,a,s,e⟩ := generalized_tube_lemma isCompact_singleton
    v.dom.outer.periodicTorus.isCompact_range_torusMap o₁ i
  have j : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ range (Forms.torusMap v.S v.w),
      ContinuousAt (L t) x := by
    filter_upwards [r.mem_nhds (a (mem_singleton _))] with t ht x hx
    have c : ContDiffAt ℝ 1 (Function.uncurry L) (t,x) := @e (t,x) ⟨ht,s hx⟩
    exact c.continuousAt.comp (f:=fun x => (t,x)) (continuous_const.prodMk continuous_id).continuousAt
  have q : ContinuousAt (fun t => sheet Ψ o (secant L t) Z) 0 := by
    let f := fun z : ℝ × Plane => (z.1,movedPoint Ψ o z.2)
    have c : Continuous f := continuous_fst.prodMk ((u.reg.point_smooth o).continuous.comp continuous_snd)
    unfold sheet
    simp_rw [Outer.Affine.flux_rate u.reg]
    apply continuous_cell
    intro y
    filter_upwards [(c.tendsto (0,y)).eventually (secant_near (h _ (mem_range_self y)))]
      with z hz
    have g := (hz.comp (f:=f) c.continuousAt).clm_apply ((b.comp c.snd).continuousAt)
    exact ((u.reg.area_smooth o).continuous.comp continuous_snd).continuousAt.mul
      (g.inner ((u.reg.normal_smooth o).continuous.comp continuous_snd).continuousAt)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine (q.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,j.filter_mono nhdsWithin_le_nhds] with t nt ht
  rw [zero_add,← sheet_factor u j.self_of_nhds ht b,smul_eq_mul,inv_mul_cancel_left₀ nt]

theorem material_derivative (a : Regular Q) (c : Regular R) (l : Q 0 = Homeomorph.refl _)
    (z : R 0 = Homeomorph.refl _) (b : Continuous Z) (γ : ℝ) :
    HasDerivAt (fun t => sheet Ψ o (tractionMap v.G Q R (μ*q) γ t) Z)
      (sheet Ψ o (tractionRate v.G (Material.velocity Q 0) (Material.velocity R 0) (μ*q) γ) Z) 0 := by
  have s (x) (hx : x ∈ range (movedPoint Ψ o)) : ContDiffAt ℝ 1 v.G x := by
    obtain ⟨y,rfl⟩ := hx
    exact field_smooth u y
  convert sheet_deriv u (L:=tractionMap v.G Q R (μ*q) γ)
    (fun _ hx => traction_smooth a c l z (s _ hx) _ _) b using 1
  apply flux_eq u.reg
  intro x hx
  dsimp only
  rw [traction_rate a c l z (s _ hx)]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
