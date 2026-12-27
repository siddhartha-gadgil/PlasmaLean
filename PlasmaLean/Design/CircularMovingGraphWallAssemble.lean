/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallMinimum
public import PlasmaLean.Design.CircularMovingGraphWallJump

/-! # Summing the path variations of the three physical regions -/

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

def firstIntegral (D : Set Space) (V B : Space → Space) (p : ℝ) := ∫ x in D, first V B p x

def residual (D : Set Space) (V B : Space → Space) (p : ℝ) :=
  (∫ x in D, second V B p x) - Load.energy D (frozen V B)

variable {f g : Label}

include u

theorem surface_variations (cv : ContDiff ℝ 2 V) (supp : tsupport V ⊆ W)
    (fi : ∀ z, ⟪V (movedPoint Ψ i z),movedNormal Ψ i z⟫ = f z)
    (fo : ∀ z, ⟪V (movedPoint Ψ o z),movedNormal Ψ o z⟫ = g z) :
    let I := core v.R v.z
    let O := core v.S v.w
    let B := H+v.correction.Y
    firstIntegral I V v.F (μ*p) + firstIntegral (O \ I) V v.G (μ*q) +
      firstIntegral (W \ O) V B 0 = 0 ∧
    residual I V v.F (μ*p) + residual (O \ I) V v.G (μ*q) + residual (W \ O) V B 0 =
      Load.potential (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) f +
      Load.potential (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G B) g := by
  have kv : HasCompactSupport V :=
    u.wall.cp.of_isClosed_subset (isClosed_tsupport _) (supp.trans subset_closure)
  obtain ⟨a,b⟩ := (inner_side v).variations cv kv (μ*p)
  obtain ⟨c,d⟩ := (middle_side u).variations cv kv (μ*q)
  obtain ⟨e,h⟩ := (outer_side u).variations cv kv 0
  obtain ⟨x,y,z,w⟩ := wall_jump u cv fi fo
  exact ⟨(balance_sum u supp a c e).trans (by rw [x,y,add_zero]),
    (balance_sum u supp b d h).trans (congrArg₂ (· + ·) z w)⟩

omit u in
theorem add_regions {I J E : ℝ → ℝ} {i j k a d w μ : ℝ}
    (x : Tendsto (fun r => (I r - I 0 - 2*r*i)/r^2) (𝓝[≠] 0) (𝓝 a))
    (y : Tendsto (fun r => (J r - J 0 - 2*r*j)/r^2) (𝓝[≠] 0) (𝓝 d))
    (z : Tendsto (fun r => (E r - E 0 - 2*r*k)/r^2) (𝓝[≠] 0) (𝓝 w))
    (l : i+j+k=0) :
    let energy := fun r => (I r + J r + E r)/(2*μ)
    Tendsto (fun r => 2*(energy r - energy 0)/r^2) (𝓝[≠] 0) (𝓝 (μ⁻¹*(a+d+w))) := by
  intro energy
  apply (((x.add y).add z).const_mul μ⁻¹).congr'
  filter_upwards with r
  dsimp only [energy]
  rw [show k = -(i+j) from by linarith only [l] ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Region expansion for the physical displacement X. The common change
of domain uses V. Their difference can be tangential on the boundary. -/
def RegionPath (D : Set Space) (V X B : Space → Space) (p γ : ℝ) (E : ℝ → ℝ) :=
  Tendsto (fun r => (E r - E 0 - 2*r*firstIntegral D V B p)/r^2) (𝓝[≠] 0)
    (𝓝 (residual D V B p + Load.energy D (frozen X B) +
      γ*p*(∫ x in D, fieldDiv X x ^ 2)))

omit u in
theorem Side.common {D : Set Space} (s : Side D B)
    (cv : ContDiff ℝ 2 V) (p : ℝ) {γ : ℝ} (hg : 1 < γ) :
    RegionPath D V V B p γ (fun r => ∫ x in D, material V B p γ r x) := by
  rw [RegionPath,residual,sub_add_cancel]
  exact material_limit cv s.cp s.md s.cont p hg

def EnergyPath (D W : Set Space) (V B : Space → Space) (μ : ℝ)
    (I J : ℝ → ℝ) (Q : ℝ) : Prop :=
  ∃ m : ℝ → ℝ, m 0 = Load.energy D B ∧ (∀ᶠ r in 𝓝 0, MinimumAt W D V B r (m r)) ∧
    let energy := fun r => (I r + J r + m r)/(2*μ)
    Tendsto (fun r => 2*(energy r - energy 0)/r^2) (𝓝[≠] 0) (𝓝 Q)

theorem assemble {X Y : Space → Space} (pm : 0 < μ) (cv : ContDiff ℝ 2 V)
    (d : WallMotion i o Ψ W f g X Y V)
    (fi : ∀ z, ⟪V (movedPoint Ψ i z),movedNormal Ψ i z⟫ = f z)
    {I R : ℝ → ℝ} {γ : ℝ}
    (ei : RegionPath (core v.R v.z) V X v.F (μ*p) γ I)
    (eo : RegionPath (core v.S v.w \ core v.R v.z) V Y v.G (μ*q) γ R) :
    ∃ T, WallResponse v H W g T ∧
      EnergyPath (W \ core v.S v.w) W V (H+v.correction.Y) μ I R
        (wallQuadratic v H i o Ψ W f g X Y T μ γ p q) := by
  obtain ⟨T,m,resp,zero,mini,lim⟩ := vacuum_path u cv d
  obtain ⟨lin,surf⟩ := surface_variations u cv d.supp fi d.last
  refine ⟨T,resp,m,zero,mini,?_⟩
  have h := add_regions (μ := μ) ei eo lim lin
  have change_limit {F : ℝ → ℝ} {a b : ℝ} (t : Tendsto F (𝓝[≠] 0) (𝓝 a))
      (eq : a = b) : Tendsto F (𝓝[≠] 0) (𝓝 b) := eq ▸ t
  refine change_limit h ?_
  dsimp only [wallQuadratic,wallMagnetic,wallCompression,residual]
  unfold residual at surf
  field_simp
  linarith only [surf]

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
