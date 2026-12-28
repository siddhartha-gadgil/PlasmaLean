/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticExtension

/-! # One continuous radiation coefficient for all settings on the protected tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

variable {τ b c ε h η U Λ r A : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}


variable {M : ℝ} {F : Space → ℝ}

/-- The auxiliary coefficient is bounded on all of space and equals
the physical field square throughout the outer tube. The inner tube
includes enough room for backward transport throughout the pulse. -/
structure MagneticEnvelope (d : Device τ b) (ε r Λ M : ℝ) (F : Space → ℝ) : Prop where
  cone : MagneticCone d r Λ
  continuous : Continuous F
  lower : ∀ z, 4 ≤ F z
  upper : ∀ z, F z ≤ M
  onTube : ∀ z ∈ axisTube r Λ,
    F z = ‖magneticUnit ε • d.v.field d.H (Dilation.back (SI.light*Λ) z)‖^2

/-- The same coefficient agrees with every undisturbed run on this
tube for every pulse time. -/
theorem MagneticEnvelope.agrees (env : MagneticEnvelope d ε r Λ M F)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (h : run.Undisturbed) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10)
    (z : Space) (hz : z ∈ axisTube r Λ) :
    F z = ‖run.system.B t z‖^2 := by
  rw [env.onTube z hz,(h.2 t ht z (env.cone.outer.quiet hz).2).2]

/-- Equality holds along the entire backward ray from an interior
observation point, including both endpoints. -/
theorem MagneticEnvelope.backwards (env : MagneticEnvelope d ε r Λ M F)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (h : run.Undisturbed) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) t)
    (z : Space) (hz : z ∈ axisTube (r/2) Λ) (v : Space) (hv : ‖v‖ ≤ SI.light) :
    F (z - (t-u) • v) = ‖run.system.B u (z - (t-u) • v)‖^2 :=
  env.agrees run h u ⟨hu.1,hu.2.trans ht.2⟩ _ (env.cone.ray t ht u hu z hz v hv)

/-- At a fixed physical permittivity the global upper bound and a single
reference function can be chosen independently of dilation, settings and
the run. Only the pullback to physical space changes with dilation. -/
theorem magnetic_envelope_reference (d : Device τ b) (he : 0 < ε)
    (target : 2 < magneticUnit ε * (d.l/2)) :
    ∃ (M : ℝ) (G : Space → ℝ), 4 ≤ M ∧ Continuous G ∧
      ∀ {r Λ : ℝ}, MagneticCone d r Λ →
        MagneticEnvelope d ε r Λ M (G ∘ Dilation.back (SI.light*Λ)) := by
  obtain ⟨M,G,pm,cg,b,k⟩ := reference_extension d ε
  refine ⟨M,G,pm,cg,?_⟩
  intro r Λ cone
  refine ⟨cone,cg.comp (by unfold Dilation.back; fun_prop),
    fun z => (b _).1,fun z => (b _).2,?_⟩
  intro z hz
  have a := (cone.outer.quiet hz).1
  rw [Function.comp_apply,k _ a]
  apply max_eq_right
  have p := magnetic_positive he
  have high := target.trans (mul_lt_mul_of_pos_left (cone.outer.lower z hz) p)
  rw [norm_smul,Real.norm_of_nonneg p.le]
  exact (show (4:ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) high.le 2)

/-- Retain a given tube radius from the same high-field family. -/
theorem magnetic_envelope (he : 0 < ε) (target : 2 < magneticUnit ε * (d.l/2))
    (tubes : ∀ᶠ Λ : ℝ in atTop, MagneticTube d r Λ) :
    ∃ M : ℝ, 4 ≤ M ∧ ∀ᶠ Λ : ℝ in atTop,
      ∃ F : Space → ℝ, MagneticEnvelope d ε r Λ M F := by
  obtain ⟨M,G,pm,_,ready⟩ := magnetic_envelope_reference d he target
  refine ⟨M,pm,?_⟩
  filter_upwards [magnetic_cone tubes] with Λ cone
  exact ⟨_,ready cone⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
