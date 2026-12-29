/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationPersistence

/-! # Energy windows uniform in the duration of a nonlinear pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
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
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

namespace Interior

variable {P : ℝ → Space ≃ₜ Space} {Ω : Set Space} {B : Space → Space} {a : ℝ} {I' : Set ℝ}

variable {x : Space} {r T : ℝ}

/-- No hypothesis on the measure of the cell boundary. -/
theorem kinetic_continuous (c : Regular P) (cp : IsCompact (closure D)) (μ ρ : ℝ) :
    Continuous (kinetic D P μ ρ) := by
  have f : Continuous (Function.uncurry (fun t y => μ*ρ*‖Material.velocity P t y‖^2)) :=
    continuous_const.mul ((smooth_velocity c).continuous.norm.pow _)
  have e := continuous_parametric_integral_of_continuous (μ := volume.restrict D) f cp
  rw [Measure.restrict_restrict isClosed_closure.measurableSet,
    inter_eq_self_of_subset_right subset_closure] at e
  exact e

theorem motionEnergy_continuous (h : MotionOn v W m I) (μ ρ σ : ℝ) :
    Continuous (motionEnergy v μ ρ σ m) :=
  (kinetic_continuous h.inner v.dom.ci μ ρ).add
    (kinetic_continuous h.shell
      (v.dom.co.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)) μ σ)

/-- The initial subinterval may also respect any open condition on time,
for instance a strict energy window. -/
theorem rate_bounds_with (c : Regular P) (e : P 0 = Homeomorph.refl _) (op : IsOpen D)
    (hx : x ∈ D) (pt : 0 < T) (w : Material.velocity P 0 x ≠ 0)
    (d : fieldDiv (Material.velocity P 0) x ≠ 0)
    {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 (0:ℝ), p t) :
    ∃ τ ∈ Ioc 0 T, ∃ r > 0, ball x r ⊆ D ∧ RateBounds P (Icc 0 τ) x r ∧
      ∀ t ∈ Icc 0 τ, p t := by
  obtain ⟨L,hL,r,pr,k,b⟩ := rate_bounds c e op hx pt w d
  obtain ⟨τ,pos,s⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem hp (ge_mem_nhds hL.1)))
  have t : τ ≤ L := (s (right_mem_Icc.mpr pos.le)).2
  have i : Icc 0 τ ⊆ Icc 0 L := Icc_subset_Icc_right t
  exact ⟨τ,⟨pos,t.trans hL.2⟩,r,pr,k,⟨b.moving,b.compressing,
    fun _ ht => b.speed _ (i ht),fun _ ht _ hs => b.travel _ (i ht) _ (i hs),
    fun _ ht _ hs => b.relative _ (i ht) _ (i hs)⟩,fun _ ht => (s ht).1⟩

end Interior

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
