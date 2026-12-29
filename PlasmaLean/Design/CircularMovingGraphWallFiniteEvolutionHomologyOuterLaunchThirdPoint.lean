/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThirdForce

/-! # Strong momentum equation up to the boundary -/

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

namespace Third

open Quadratic


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}
variable {S T : ℝ → Space ≃ₜ Space} {L₀ : Set (Space → Space)} {τ δ₀ : ℝ}
variable {B : Space → Space} {c e : Space}


theorem pointwise (o : IsOpen D) (s : Side D B) (a : Regular Q) (j : Oriented Q t D)
    (r : PiolaBalance D B Q μ q σ γ t) (c : Space) (x : Space) (hx : x ∈ closure D) :
    μ*σ*⟪c,acceleration Q t x⟫ =
      ⟪fderiv ℝ (frozen B Q t) x (B x),c⟫ -
        fderiv ℝ (pressure B Q μ q γ t) x (fluxPull (Q t) (fun _ => c) x) := by
  let Y := fun x => μ*σ*⟪c,acceleration Q t x⟫
  let Z := fun x => ⟪fderiv ℝ (frozen B Q t) x (B x),c⟫ -
        fderiv ℝ (pressure B Q μ q γ t) x (fluxPull (Q t) (fun _ => c) x)
  have y : Continuous Y := continuous_const.mul (continuous_const.inner
    ((continuous_acceleration a).comp (continuous_const.prodMk continuous_id)))
  have h (x : Space) (hx : x ∈ closure D) : ContDiffAt ℝ 1 B x := by
    obtain ⟨U,g,m,b⟩ := s.ext
    exact b.contDiffAt (g.mem_nhds (m hx))
  have z (x : Space) (hx : x ∈ closure D) : ContinuousAt Z x := by
    obtain ⟨f,p⟩ := regular a (j x hx) (h x hx) μ q γ
    have d := (pull_div a (j x hx) (contDiff_const (c:=c))).1
    exact (((f.continuousAt_fderiv one_ne_zero).clm_apply
      (h x hx).continuousAt).inner continuousAt_const).sub
        ((p.continuousAt_fderiv one_ne_zero).clm_apply d.continuousAt)
  have e : Y =ᵐ[volume.restrict D] Z := by
    have cc : ContDiff ℝ 1 (fun _ : Space => c) := contDiff_const
    obtain ⟨V,k,g⟩ := vector_lift s a j cc μ q γ
    have m := (piola_integrable a j s.cp s.md (side_mem s) μ q σ γ
      (fun _ _ => cc.contDiffAt)).sub (Rest.div_int s.cp k)
    have w := residual_ae o s.cp cc k (g.mono subset_closure) r m
    apply (ae_restrict_iff' s.md).mpr
    filter_upwards [w] with u hu b
    have n := hu b
    have i := (g.eventuallyEq_of_mem (mem_of_superset (o.mem_nhds b) subset_closure)).fderiv_eq
      (𝕜:=ℝ)
    rw [fieldDiv,i,← fieldDiv,div_vector a (j _ (subset_closure b))
      (h _ (subset_closure b)) (s.div _ b)] at n
    simpa [Y,Z,piolaWork,Material.contract] using n
  have w := Measure.eqOn_open_of_ae_eq e o y.continuousOn
    (fun _ b => (z _ (subset_closure b)).continuousWithinAt)
  have : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique (y.continuousAt.continuousWithinAt (s:=D))
    ((z x hx).continuousWithinAt.congr' (w.eventuallyEq_of_mem self_mem_nhdsWithin).symm)

theorem material (o : IsOpen D) (s : Side D B) (a : Regular Q) (j : Oriented Q t D)
    (r : PiolaBalance D B Q μ q σ γ t) (x : Space) (hx : x ∈ closure D) (e : Space) :
    μ*σ*⟪Material.F Q t x e,acceleration Q t x⟫ =
      ⟪fderiv ℝ (frozen B Q t) x (B x),Material.F Q t x e⟫ -
        Material.J Q t x * fderiv ℝ (pressure B Q μ q γ t) x e := by
  rw [pointwise o s a j r _ x hx]
  have d : fluxPull (Q t) (fun _ => Material.F Q t x e) x = Material.J Q t x • e :=
    congrArg (Material.J Q t x • ·) ((invertible (j x hx)).inverse_apply_self e)
  rw [d,map_smul,smul_eq_mul]

end Third

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
