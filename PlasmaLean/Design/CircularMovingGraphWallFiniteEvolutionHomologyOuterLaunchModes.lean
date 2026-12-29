/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchLinearForm

/-! # Normal speeds and the weighted pairing for transverse strains -/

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
variable {E : Submodule ℝ (Plane → ℝ)} {f₀ g₀ w : Plane → ℝ}
variable {d : ℝ × Space}


def speeds (Ψ : Space ≃ₜ Space) (o : CurvedFace) : Submodule ℝ (Plane → ℝ) where
  carrier := {g | ∃ V, ContDiff ℝ 2 V ∧ trace Ψ o V = g}
  zero_mem' := ⟨0,contDiff_const,trace_zero Ψ o⟩
  add_mem' := by
    rintro _ _ ⟨V,c,rfl⟩ ⟨Z,e,rfl⟩
    exact ⟨V+Z,c.add e,trace_add Ψ o V Z⟩
  smul_mem' := by
    rintro r _ ⟨V,c,rfl⟩
    exact ⟨r • V,c.const_smul r,trace_smul Ψ o r V⟩

theorem speed_lift (s : f₀ ∈ speeds Ψ o) :
    ∃ V, ContDiff ℝ 2 V ∧ trace Ψ o V = f₀ := s

theorem speed_cont (a : RegularMove Ψ) (s : f₀ ∈ speeds Ψ o) : Continuous f₀ := by
  obtain ⟨_,c,rfl⟩ := speed_lift s
  exact trace_cont a o c.continuous

theorem speed_smooth (a : RegularMove Ψ) (s : f₀ ∈ speeds Ψ o) : ContDiff ℝ 2 f₀ := by
  obtain ⟨_,c,rfl⟩ := speed_lift s
  exact (c.comp ((a.point_smooth o).of_le (by norm_num))).inner ℝ
    ((a.normal_smooth o).of_le (by norm_num))

theorem speed_single (s : f₀ ∈ speeds Ψ o) (y z : Plane)
    (h : o.toTestFace.map y = o.toTestFace.map z) : f₀ y = f₀ z := by
  obtain ⟨_,_,rfl⟩ := speed_lift s
  dsimp only [trace,movedPoint]
  rw [h,movedNormal_descends Ψ o _ _ h]

def pairingOn (w f g : Plane → ℝ) := ∫ y, w y * f y * g y ∂cellMeasure

theorem pairing_swap (w f g : Plane → ℝ) : pairingOn w f g = pairingOn w g f := by
  apply integral_congr_ae
  filter_upwards with z
  ring

theorem pairing_add (cw : Continuous w) (f : Continuous f₀) (g : Continuous g₀)
    {h : Plane → ℝ} (k : Continuous h) :
    pairingOn w f₀ (g₀+h) = pairingOn w f₀ g₀ + pairingOn w f₀ h := by
  erw [pairingOn,pairingOn,pairingOn,← integral_add (cell_integrable ((cw.mul f).mul g))
    (cell_integrable ((cw.mul f).mul k))]
  apply integral_congr_ae
  filter_upwards with y
  rw [Pi.add_apply,mul_add]
  rfl

theorem pairing_smul (w f g : Plane → ℝ) (r : ℝ) :
    pairingOn w f (r • g) = r * pairingOn w f g := by
  rw [pairingOn,pairingOn,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

def pairingDual (a : RegularMove Ψ) (s : E ≤ speeds Ψ o)
    (cw : Continuous w) (f : Continuous f₀) : Module.Dual ℝ E where
  toFun g := pairingOn w f₀ g
  map_add' g h := pairing_add cw f (speed_cont a (s g.property)) (speed_cont a (s h.property))
  map_smul' r g := pairing_smul w f₀ g r

def pairingForm (a : RegularMove Ψ) (s : E ≤ speeds Ψ o)
    (cw : Continuous w) : LinearMap.BilinForm ℝ E where
  toFun f := pairingDual a s cw (speed_cont a (s f.property))
  map_add' := by
    intro f g
    ext h
    change pairingOn w (f.val + g.val) h.val = pairingOn w f.val h.val + pairingOn w g.val h.val
    rw [pairing_swap,pairing_add cw (speed_cont a (s h.property))
      (speed_cont a (s f.property)) (speed_cont a (s g.property)),
      pairing_swap w h.val f.val,pairing_swap w h.val g.val]
  map_smul' := by
    intro r f
    ext h
    change pairingOn w (r • f.val) h.val = r * pairingOn w f.val h.val
    rw [pairing_swap,pairing_smul,pairing_swap]

theorem matching (a : RegularMove Ψ) (s : E ≤ speeds Ψ o) [FiniteDimensional ℝ E]
    (cw : Continuous w)
    (d : ∀ f ∈ speeds Ψ o, f ≠ 0 → 0 < pairingOn w f f)
    (L : Module.Dual ℝ E) :
    ∃ f ∈ E, ∀ g, ∀ e : g ∈ E, pairingOn w f g = L ⟨g,e⟩ := by
  let B := pairingForm a s cw
  have b (x : E) (h : B x x = 0) : x = 0 := by
    apply Subtype.ext
    by_contra j
    exact (d x (s x.property) j).ne' h
  have n : B.Nondegenerate := ⟨fun x h => b x (h x),fun x h => b x (h x)⟩
  obtain ⟨x,j⟩ := (B.toDual n).surjective L
  exact ⟨x,x.property,fun g e => LinearMap.congr_fun j ⟨g,e⟩⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
