/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallCorePath

/-! # Energy along the two moving plasma regions and the minimum in the vacuum -/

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
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
variable {B V : Space → Space} {x : Space}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

variable {X Y : Space → Space} {f g : Label} {Φ : ℝ → Space ≃ₜ Space}

/-- The inner energy is evaluated in two steps. First the inner plasma
moves by a label change within the core. Then the two plasma regions
move together. The density ratio is raised to the adiabatic exponent.
The vacuum energy is minimized on the moving shell. -/
def Realizes (v : TraceVacuum l j A M G F) (H : Space → Space)
    (i o : CurvedFace) (W : Set Space) (Ψ : Space ≃ₜ Space)
    (μ p q : ℝ) (f g : Label) (X Y V : Space → Space) (Φ : ℝ → Space ≃ₜ Space)
    (T : ShellL2 (W \ core v.S v.w)) (γ : ℝ) : Prop :=
  let I := core v.R v.z
  let O := core v.S v.w
  let Q := wallQuadratic v H i o Ψ W f g X Y T μ γ p q
  EnergyPath (W \ O) W V (H+v.correction.Y) μ
    (fun r => ∫ x in I, relativeMaterial V (advected v.F Φ r) (concentration Φ r) (μ*p) γ r x)
    (fun r => ∫ x in O \ I, material V v.G (μ*q) γ r x) Q

def PhysicalVariation (v : TraceVacuum l j A M G F) (H : Space → Space)
    (i o : CurvedFace) (W : Set Space) (Ψ : Space ≃ₜ Space)
    (μ p q : ℝ) (f g : Label) (X Y V : Space → Space) (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  ContDiff ℝ 2 V ∧ tsupport V ⊆ W ∧ (∀ x ∈ closure (core v.S v.w), V =ᶠ[𝓝 x] Y) ∧
    CorePath (core v.R v.z) V X Φ ∧
    (∃! T, WallResponse v H W g T) ∧
    ∀ T, WallResponse v H W g T → ∀ γ, 1 < γ →
      Realizes v H i o W Ψ μ p q f g X Y V Φ T γ ∧
      0 ≤ wallQuadratic v H i o Ψ W f g X Y T μ γ p q

include u

theorem realizes (pm : 0 < μ) (cv : ContDiff ℝ 2 V)
    (same : ∀ x ∈ closure (core v.S v.w), V =ᶠ[𝓝 x] Y)
    (d : WallMotion i o Ψ W f g X Y V)
    (fi : ∀ z, ⟪V (movedPoint Ψ i z),movedNormal Ψ i z⟫ = f z)
    (h : CorePath (core v.R v.z) V X Φ)
    (r : Relative (core v.R v.z) v.F (X-V) (advected v.F Φ) (concentration Φ)) :
    PhysicalVariation v H i o W Ψ μ p q f g X Y V Φ := by
  have mot : PlasmaMotion i o Ψ f g X Y := ⟨d.cx,d.cy,d.first,d.inner,d.outer⟩
  obtain ⟨uniq,pos⟩ := u.stable f g X Y mot
  refine ⟨cv,d.supp,same,h,uniq,?_⟩
  intro T t γ hg
  have first := relative_core u cv d.cx (slide_sub d.first fi) r hg
  have second := (middle_side u).shared cv
    (fun _ m => same _ (subset_closure m.1)) (μ*q) hg
  obtain ⟨R,w,p⟩ := assemble u pm cv d fi first second
  rw [uniq.unique w t] at p
  exact ⟨p,(pos T t γ (by linarith)).1⟩

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
