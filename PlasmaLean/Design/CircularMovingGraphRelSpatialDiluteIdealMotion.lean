/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteIdealScale

/-! # Mass and strain of a physical displacement at reduced pressure -/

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

open Bath.Burn.Rel.Mild.Pulse.Spatial Stress
namespace Dilated

namespace Physical
open Device.LaunchSI Bath.Burn Bath.Burn.Rel Bath.Burn.Rel.Mild
open GraphMetric.Dilation WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    {u : WallData v H pulsePermeability p q b i o U V D W Ψ C}
    {ρ σ γ : ℝ} {s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1}
    (e : Evolution u s) {L a : ℝ} (pl : 0 < L)

/-- Displacement weighted by the square roots of the two diluted densities. -/
def embed (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1) (pl : 0 < L)
    (a : ℝ) : s.V →L[ℝ] Velocity v L :=
  a⁻¹ • displacement s pl

def form (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1) (L a : ℝ) (x : s.V) :=
  potential s L x / a^2

def energy (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1) (L a : ℝ)
    (z : s.V × Velocity v L) := ‖z.2‖^2 + form s L a z.1

/-- The core, the middle region, the vacuum response, and both moving sheets
are evaluated in the same physical units as the launch. -/
structure Represents (a : ℝ) (x : s.V) (f g : Label) (P Q : Space → Space) : Prop where
  core : ⇑(embed s pl a x).fst =ᵐ[volume.restrict (Dilation.back L ⁻¹' Core v)]
    √(ρ/a^2) • P
  middle : ⇑(embed s pl a x).snd =ᵐ[volume.restrict (Dilation.back L ⁻¹' Middle v)]
    √(σ/a^2) • Q
  magnetic₁ : ⇑(Bcore e pl (index a) x) =ᵐ[volume.restrict (Dilation.back L ⁻¹' Core v)]
    frozen P (Device.LaunchSI.strength a • (v.F ∘ Dilation.back L))
  magnetic₂ : ⇑(Bmiddle e pl (index a) x) =ᵐ[volume.restrict (Dilation.back L ⁻¹' Middle v)]
    frozen Q (Device.LaunchSI.strength a • (v.G ∘ Dilation.back L))
  compression₁ : ⇑(divCore e pl x) =ᵐ[volume.restrict (Dilation.back L ⁻¹' Core v)] fieldDiv P
  compression₂ : ⇑(divMiddle e pl x) =ᵐ[volume.restrict (Dilation.back L ⁻¹' Middle v)] fieldDiv Q
  h₁ : ∀ k, (innerHeight e L x) k = coefficients i f k
  h₂ : ∀ k, (outerHeight e L x) k = coefficients o g k
  least : response v H W L a g (Bwall e pl (index a) x)
  energy : form s L a x = quadratic v H i o Ψ W L a f g P Q (Bwall e pl (index a) x) γ (p/a^2) (q/a^2)


private theorem mass_ae {Ω : Set Space} {r : ℝ} {P : Space → Space} {y : ShellL2 Ω}
    (ha : 0 < a) (hr : 0 ≤ r) (u : ⇑y =ᵐ[volume.restrict Ω] √r • P) :
    ⇑(a⁻¹ • y : ShellL2 Ω) =ᵐ[volume.restrict Ω] √(r/a^2) • P := by
  rw [Real.sqrt_div hr,Real.sqrt_sq ha.le,div_eq_inv_mul,← smul_smul]
  filter_upwards [Lp.coeFn_smul a⁻¹ y,u] with x hx hy
  rw [hx,Pi.smul_apply,Pi.smul_apply,hy]

theorem realize (ha : 0 < a) (hr : 0 ≤ ρ) (hs : 0 ≤ σ)
    {x : s.V} {f g : Label} {P Q : Space → Space}
    (h : Dilated.Represents e pl (index a) x f g P Q) :
    Represents e pl a x f g P Q := by
  refine ⟨mass_ae ha hr h.core,mass_ae ha hs h.middle,?_,?_,h.compression₁,h.compression₂,
    h.h₁,h.h₂,?_,?_⟩
  · simpa only [field_eq ha] using h.magnetic₁
  · simpa only [field_eq ha] using h.magnetic₂
  · simpa only [response,Amplitude.response,field_eq ha] using h.least
  rw [form,h.energy,quadratic_eq ha]

end Physical
end Dilated
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
